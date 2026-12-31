import Init

/-!
An ordinary two-colour Ramsey lower bound. Vertices are the naturals below n.
Only cross edges matter. The two lists may have any internal edge colours.
-/
namespace Bicliques

abbrev Colouring := Nat → Nat → Bool

def Valid (n : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, x < n

def Copy (g : Colouring) (c : Bool) (xs ys : List Nat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y ∧ g x y = c

/-- A colouring on n vertices witnessing R(K_{s,t}, K_{s,t}) ≥ n + 1. -/
def LowerBound (n s t : Nat) : Prop :=
  ∃ g : Colouring, (∀ x, x < n → ∀ y, y < n → g x y = g y x) ∧
    ∀ xs ys, Valid n xs → Valid n ys → xs.length = s → ys.length = t →
      ∀ c, ¬ Copy g c xs ys

private theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem same {x y : Bool} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

private def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => p i && every p i

private theorem extract {p : Nat → Bool} {n : Nat} (h : every p n = true)
    {x : Nat} (hx : x < n) : p x = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hx)
  | succ i ih =>
    have a := both (a := p i) (b := every p i) h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with
    | inl e => exact e.symm ▸ a.1
    | inr l => exact ih a.2 l

private def down : Nat → List Nat
  | 0 => []
  | n+1 => n :: down n

private theorem inDown {x n : Nat} (h : x < n) : x ∈ down n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ i ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => subst x; exact .head _
    | inr l => exact .tail _ (ih l)

private def keep (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x::xs => if p x then x :: keep p xs else keep p xs

private theorem kept {x : Nat} {p : Nat → Bool} {xs : List Nat}
    (hx : x ∈ xs) (h : p x = true) : x ∈ keep p xs := by
  induction hx with
  | head xs => rw [keep, ite_eq_left h]; exact .head _
  | tail y _ ih =>
    rw [keep]
    split
    · exact .tail _ ih
    · exact ih

-- Remove one occurrence without using quotient or set cardinality lemmas.
private theorem removeOne {x : Nat} {pool : List Nat} (hx : x ∈ pool) :
    ∃ rest : List Nat, pool.length = rest.length + 1 ∧
      ∀ z ∈ pool, x ≠ z → z ∈ rest := by
  induction hx with
  | head xs =>
    refine ⟨xs, rfl, ?_⟩
    intro z hz ne
    cases hz with
    | head => exact False.elim (ne rfl)
    | tail _ h => exact h
  | tail y _ ih =>
    obtain ⟨rest, len, fits⟩ := ih
    refine ⟨y :: rest, congrArg Nat.succ len, ?_⟩
    intro z hz ne
    cases hz with
    | head => exact .head _
    | tail _ h => exact .tail _ (fits _ h ne)

private theorem capacity {xs pool : List Nat} (uniq : xs.Nodup)
    (fits : ∀ x ∈ xs, x ∈ pool) : xs.length ≤ pool.length := by
  induction xs generalizing pool with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨ne, tail⟩ := List.pairwise_cons.mp uniq
    obtain ⟨rest, len, sub⟩ := removeOne (fits x (.head _))
    rw [len]
    exact Nat.succ_le_succ (ih tail (fun z hz => sub z (fits z (.tail _ hz)) (ne z hz)))

private def imageOf (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: imageOf f xs

private theorem imLen (f : Nat → Nat) (xs : List Nat) :
    (imageOf f xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem preimage {f : Nat → Nat} {xs : List Nat} {y : Nat}
    (h : y ∈ imageOf f xs) : ∃ x ∈ xs, f x = y := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
    rw [imageOf] at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ h =>
      obtain ⟨z,hz,hf⟩ := ih h
      exact ⟨z, .tail _ hz, hf⟩

private structure Action (n : Nat) (g : Colouring) (f : Nat → Nat) (swap : Bool → Bool) : Prop where
  bound : ∀ x, x < n → f x < n
  distinct : ∀ x, x < n → ∀ y, y < n → x ≠ y → f x ≠ f y
  edge : ∀ x, x < n → ∀ y, y < n → x ≠ y → g (f x) (f y) = swap (g x y)

private theorem transport {n g f swap} (a : Action n g f swap) {xs : List Nat}
    (v : Valid n xs) : Valid n (imageOf f xs) := by
  constructor
  · induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨ne,tail⟩ := List.pairwise_cons.mp v.1
      apply List.pairwise_cons.mpr
      constructor
      · intro y hy
        obtain ⟨z,hz,rfl⟩ := preimage hy
        exact a.distinct _ (v.2 _ (.head _)) _ (v.2 _ (.tail _ hz)) (ne z hz)
      · exact ih ⟨tail, fun _ h => v.2 _ (.tail _ h)⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := preimage hy
    exact a.bound _ (v.2 _ hx)

private def Hit (n : Nat) (g : Colouring) (k t x y : Nat) : Prop :=
  ∃ zs rs : List Nat, Valid n (x::y::zs) ∧ Valid n rs ∧ zs.length = k ∧
    rs.length = t ∧ ∃ c, Copy g c (x::y::zs) rs

private theorem move {n g f swap k t x y} (a : Action n g f swap)
    (h : Hit n g k t x y) : Hit n g k t (f x) (f y) := by
  obtain ⟨zs,rs,v,w,l,m,c,hc⟩ := h
  refine ⟨imageOf f zs, imageOf f rs, transport a v, transport a w,
          (imLen f zs).trans l, (imLen f rs).trans m, swap c, ?_⟩
  intro u hu b hb
  obtain ⟨i,hi,rfl⟩ := preimage (xs := x::y::zs) (f := f) hu
  obtain ⟨j,hj,rfl⟩ := preimage hb
  obtain ⟨ne,e⟩ := hc _ hi _ hj
  exact ⟨a.distinct i (v.2 _ hi) j (w.2 _ hj) ne,
         (a.edge i (v.2 _ hi) j (w.2 _ hj) ne).trans (congrArg swap e)⟩

-- In power order this is multiplication by the inverse generator.
private def step (n : Nat) : Nat → Nat
  | 0 => 0
  | 1 => n-1
  | i+2 => i+1

-- The double step brings every nonzero index to 1 or 2.
-- A second permutation fixes 0 and sends 2 to 1.
private def hop (n i : Nat) := step n (step n i)

private theorem lowerIndex {p : Nat → Prop} {n : Nat}
    (advance : ∀ i, p i → p (hop n i)) (last : p 2 → p 1)
    (x : Nat) (h : p (x+1)) : p 1 := by
  have aux (i : Nat) : (p (i+1) → p 1) ∧ (p (i+2) → p 1) := by
    induction i with
    | zero => exact ⟨id, last⟩
    | succ j ih => exact ⟨ih.2, fun e => ih.1 (advance (j+3) e)⟩
  exact (aux x).1 h

private theorem normalise {n g flip small p q k t x y}
    (a : Action n g (hop n) p) (r : Action n g small q)
    (r0 : small 0 = 0) (r2 : small 2 = 1)
    (b : Action n g flip id) (b1 : flip 1 = 0)
    (h : Hit n g k t x y) : Hit n g k t 0 1 := by
  have start : ∃ z, Hit n g k t 0 z := by
    cases x with
    | zero => exact ⟨y,h⟩
    | succ i =>
      have last : (∃ z, Hit n g k t 2 z) → ∃ z, Hit n g k t 1 z := by
        rintro ⟨z,hz⟩
        have v := move r hz
        rw [r2] at v
        exact ⟨_,v⟩
      have h1 := lowerIndex (p := fun j => ∃ l, Hit n g k t j l) (n := n)
        (fun _ ⟨l,hl⟩ => ⟨hop n l, move a hl⟩) last i ⟨y,h⟩
      obtain ⟨l,hl⟩ := h1
      have h2 := move b hl
      rw [b1] at h2
      exact ⟨_,h2⟩
  obtain ⟨z,hz⟩ := start
  cases z with
  | zero =>
    obtain ⟨_,_,v,_⟩ := hz
    exact False.elim ((List.pairwise_cons.mp v.1).1 0 (.head _) rfl)
  | succ i =>
    have last (u : Hit n g k t 0 2) : Hit n g k t 0 1 := by
      have v := move r u
      rw [r0, r2] at v
      exact v
    exact lowerIndex (p := Hit n g k t 0) (n := n) (fun _ e => move a e) last i hz

private def unused (x : Nat) : List Nat → Bool
  | [] => true
  | a::as => !(x == a) && unused x as

private theorem freeOf {x : Nat} {as : List Nat} (h : ∀ a ∈ as, a ≠ x) :
    unused x as = true := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have e : (x == a) = false := by
      cases hx : (x == a) with
      | false => rfl
      | true => exact False.elim (h _ (.head _) (Nat.eq_of_beq_eq_true hx).symm)
    rw [unused, e, ih (fun _ hm => h _ (.tail _ hm))]
    rfl

private def cut (g : Colouring) (c : Bool) (x : Nat) (pool : List Nat) :=
  keep (fun y => !(x == y) && (g x y == c)) pool

private theorem survives {g : Colouring} {c : Bool} {x y : Nat} {pool : List Nat}
    (e : x ≠ y ∧ g x y = c) (m : y ∈ pool) : y ∈ cut g c x pool := by
  apply kept m
  cases h : (x == y) with
  | true => exact False.elim (e.1 (Nat.eq_of_beq_eq_true h))
  | false => rw [e.2]; cases c <;> rfl

-- For each possible next left vertex, intersect the right candidates with its neighbours.
private def search (n : Nat) (g : Colouring) (c : Bool) (t : Nat) :
    Nat → List Nat → List Nat → Bool
  | 0, _, pool => Nat.ble (pool.length + 1) t
  | k+1, used, pool => every (fun x =>
      if unused x used then search n g c t k (x::used) (cut g c x pool) else true) n

private theorem sound {n g c t k used pool} (ok : search n g c t k used pool = true)
    {zs rs : List Nat} (v : Valid n zs) (w : rs.Nodup) (l : zs.length = k)
    (diff : ∀ a ∈ used, ∀ z ∈ zs, a ≠ z) (fits : ∀ y ∈ rs, y ∈ pool)
    (hc : Copy g c zs rs) : rs.length < t := by
  induction zs generalizing k used pool with
  | nil =>
    subst k
    have cap := capacity w fits
    exact Nat.lt_of_le_of_lt cap (Nat.le_of_ble_eq_true ok)
  | cons x xs ih =>
    subst k
    have avail := freeOf (x := x) (as := used) (fun _ m => diff _ m _ (.head _))
    have ne := List.pairwise_cons.mp v.1
    change search n g c t (xs.length + 1) used pool = true at ok
    rw [search] at ok
    have next := extract ok (v.2 x (.head _))
    rw [avail, ite_eq_left rfl] at next
    refine ih next ⟨ne.2, fun _ m => v.2 _ (.tail _ m)⟩ rfl ?_ ?_ ?_
    · intro a ha z hz
      cases ha with
      | head => exact ne.1 z hz
      | tail _ h => exact diff _ h z (.tail _ hz)
    · exact fun y hy => survives (hc x (.head _) y hy) (fits _ hy)
    · exact fun _ m => hc _ (.tail _ m)

private def root (n : Nat) (g : Colouring) (k t : Nat) (c : Bool) :=
  search n g c t k [0,1] (cut g c 1 (cut g c 0 (down n)))

private theorem noRoot {n g k t} (ok : ∀ c, root n g k t c = true) :
    ¬ Hit n g k t 0 1 := by
  rintro ⟨zs,rs,v,w,l,m,c,h⟩
  have a := List.pairwise_cons.mp v.1
  have b := List.pairwise_cons.mp a.2
  have less : rs.length < t := by
    refine sound (k := k) (used := [0,1]) (pool := cut g c 1 (cut g c 0 (down n)))
      (g := g) (c := c) (n := n) (ok c)
      ⟨b.2, fun _ hz => v.2 _ (.tail _ (.tail _ hz))⟩ w.1 l ?_ ?_ ?_
    · intro i hi z hz
      cases hi with
      | head => exact a.1 z (.tail _ hz)
      | tail _ h1 =>
        cases h1 with
        | head => exact b.1 z hz
        | tail _ h2 => exact False.elim (List.not_mem_nil h2)
    · intro y hy
      exact survives (h 1 (.tail _ (.head _)) y hy)
        (survives (h 0 (.head _) y hy) (inDown (w.2 y hy)))
    · exact fun _ hz => h _ (.tail _ (.tail _ hz))
  exact Nat.lt_irrefl _ (m ▸ less : t < t)

structure Graph where
  n : Nat
  bits : Nat

def Graph.edge (a : Graph) (x y : Nat) := (a.bits >>> (x * a.n + y)) % 2 == 1

private def symmetry (a : Graph) :=
  every (fun x => every (fun y => a.edge x y == a.edge y x) a.n) a.n

private def acts (a : Graph) (f : Nat → Nat) (p : Bool → Bool) :=
  every (fun x => Nat.ble (f x + 1) a.n && every (fun y =>
    if x == y then true
    else (!(f x == f y) && (a.edge (f x) (f y) == p (a.edge x y)))) a.n) a.n

private theorem eqSelf (x : Nat) : (x == x) = true := by
  induction x with
  | zero => rfl
  | succ _ ih => exact ih

private theorem actionOf {a f p} (ok : acts a f p = true) : Action a.n a.edge f p := by
  have pair (x) (hx : x < a.n) (y) (hy : y < a.n) (ne : x ≠ y) :
      f x ≠ f y ∧ a.edge (f x) (f y) = p (a.edge x y) := by
    have h := extract (both (extract ok hx)).2 hy
    cases eq : (x == y) with
    | true => exact False.elim (ne (Nat.eq_of_beq_eq_true eq))
    | false =>
      rw [eq] at h
      have s := both (a := !(f x == f y)) (b := a.edge (f x) (f y) == p (a.edge x y)) h
      refine ⟨?_, same s.2⟩
      intro e
      have e' : (f x == f y) = true := by rw [e]; exact eqSelf _
      have hn := s.1
      rw [e'] at hn
      contradiction
  exact ⟨fun _ hx => Nat.le_of_ble_eq_true (both (extract ok hx)).1,
         fun x hx y hy ne => (pair x hx y hy ne).1,
         fun x hx y hy ne => (pair x hx y hy ne).2⟩

private theorem finish (a : Graph) (flip small : Nat → Nat) (p q : Bool → Bool) (k t : Nat)
    (sym : symmetry a = true) (mult : acts a (hop a.n) p = true)
    (other : acts a small q = true) (r0 : small 0 = 0) (r2 : small 2 = 1)
    (reflect : acts a flip id = true) (atOne : flip 1 = 0)
    (red : root a.n a.edge k t true = true) (blue : root a.n a.edge k t false = true) :
    LowerBound a.n (k+2) t := by
  refine ⟨a.edge, fun _ hx _ hy => same (extract (extract sym hx) hy), ?_⟩
  intro xs ys v w l m c hc
  match xs with
  | [] => exact Nat.noConfusion (l : 0 = k+2)
  | [_] => exact Nat.noConfusion (Nat.succ.inj l : 0 = k+1)
  | x::y::zs =>
    have len : zs.length = k := Nat.succ.inj (Nat.succ.inj l)
    have h : Hit a.n a.edge k t x y := ⟨zs,ys,v,w,len,m,c,hc⟩
    have ok (b : Bool) : root a.n a.edge k t b = true := by cases b <;> assumption
    exact noRoot ok (normalise (actionOf mult) (actionOf other) r0 r2 (actionOf reflect) atOne h)

-- Bit x*n+y gives the colour at (x,y). The six-bit entries below
-- give the permutation x ↦ 1-x in the same vertex order.
def graph49 : Graph := ⟨49, 292821564869778461931984135195900578011725873734473956003115661510561737109801018953018905030858184237562755209114062827958287359088379608824316575778846368089788093122856598035461650021263642570557395005755146828363815759302950565051416061897935157758767298850225389441268593692291299823541776402020042355749230106908725800675332490545247986819224863681394515374585758081521707838197362587837770993905127557307910536440878208444230603274265214199432347951697910863944746291736735578038817091177125175194304960265235218521566613279605709555444371223733316129745965549267375878840944132821455285729165097165686561010660469214195845935922110387679693435105977404151408063124906610126999168728803830708475929299451371967637094⟩
private def flip49 (i : Nat) := (10958546109481803494689099131397692871498759288759217763599532652678162364297645179203585 >>> (6 * i)) % 64
def graph61 : Graph := ⟨61, 3583822193691748064773295507350974194218802374610440499194866120140156463501949399999118212359241859340411938350142493717429381108440448997624821741350668933035621452260399761897661496479973706367640893111668249598342416042376611221744972279509492980265366384080906654848162249293402933054310719942422900449935885027957035889975968854990328344920949896222794080485361979792950611229764970252529464588761220730734712336311678848113606681807650038634957844688257496175216082767039358700954519379831253663605653963617783523863643154184804905883586072840318397485324295324452510404376613864229708393349561112320441163401607440430869103122645040139686676574080859790995544912792019517162806530109564385514355084403998427944328026496523315831029244834388828840836706383880251234522594261312519590919125280116868482057726187290852316696640015070031387251008694899928396961405264125250669759495038243947659518530040208152186172195463836239329449533387988978411280452745822213621761836398887393548541482755402863978205517774673157763271656540298261027204889812698736826903376425622530518808087617160278401243646542019859747351210⟩
private def flip61 (i : Nat) := (141123215261081387348720659315619707503326532699270176660721775518315276598558526996503755834097062406021050369 >>> (6 * i)) % 64

-- In the field of order 49 this is x ↦ (x/g)^7, with g the generator.
private def conjugate : Nat → Nat
  | 0 => 0
  | e+1 => ((e + 47) * 7) % 48 + 1

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem sym49 : symmetry graph49 = true := by decide +kernel
private theorem hop49 : acts graph49 (hop 49) Bool.not = true := by decide +kernel
private theorem conj49 : acts graph49 conjugate id = true := by decide +kernel
private theorem refl49 : acts graph49 flip49 id = true := by decide +kernel

theorem ramsey_K3_8 : LowerBound 49 3 8 :=
  finish graph49 flip49 conjugate Bool.not id 1 8 sym49 hop49 conj49 rfl rfl refl49 rfl
    (by decide +kernel) (by decide +kernel)

#print axioms ramsey_K3_8

theorem ramsey_K4_5 : LowerBound 49 4 5 :=
  finish graph49 flip49 conjugate Bool.not id 2 5 sym49 hop49 conj49 rfl rfl refl49 rfl
    (by decide +kernel) (by decide +kernel)

#print axioms ramsey_K4_5

-- Remove one vertex on the right of a hypothetical K_{4,6}.
theorem ramsey_K4_6 : LowerBound 49 4 6 := by
  obtain ⟨g,sym,no⟩ := ramsey_K4_5
  refine ⟨g,sym,?_⟩
  intro xs ys v w l m c h
  cases ys with
  | nil => exact Nat.noConfusion (m : 0 = 6)
  | cons y ys =>
    have tail : Valid 49 ys :=
      ⟨(List.pairwise_cons.mp w.1).2, fun _ hm => w.2 _ (.tail _ hm)⟩
    exact no xs ys v tail l (Nat.succ.inj m) c
      (fun a ha b hb => h a ha b (.tail _ hb))

#print axioms ramsey_K4_6

theorem ramsey_K4_7 : LowerBound 61 4 7 :=
  finish graph61 flip61 (step 61) id Bool.not 2 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

#print axioms ramsey_K4_7

end Bicliques
