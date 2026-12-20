import Init
/-!
# Davenport constants at the cube-tiling peak

This file is a companion to
`interval_weighted_davenport_peak/IntervalWeightedDavenportPeak.lean` (math0 pull request 251).
It keeps that file's words and imports `Init` only.

A sequence of `k` elements of `(ℤ/n)^r` is `s : Cols k r`, one integer column per element.
`Free n q s` says that the digit map `x ↦ Σ xⱼ sⱼ (mod n)` is injective on digit vectors
`x ∈ {0, …, q-1}^k`. In other words, no weighted sum of the sequence is zero when every weight
is smaller than `q` in size. `Sharp n q s` says that `s` is free and that no sequence of length
`k+1` is free. Then `D_q(C_n^r) = k+1`. Throughout, `m ≥ 2`.

**Scope.** These statements are proved here, for all `m ≥ 2` and all `r`.

1. `cubeFree`. The sequence `(m, m², …, m^(r+1)), e₁, …, e_(r+1)` is free in `(ℤ/m^(r+2))^(r+1)`
   with `q = m^(r+1)`. The extra column comes first, as `cons` puts it.
2. `cubePeak`. The same sequence is sharp. So `D_q(C_(m^(r+2))^(r+1)) = r+3` at `q = m^(r+1)`.
3. `cubeBelow`. If `m^(r+1) ≤ n < m^(r+2)`, the standard basis of `(ℤ/n)^(r+1)` is sharp
   with `q = m^(r+1)`. So `D_q(C_n^(r+1)) = r+2`.
4. `cubeDip` (the cliff). In rank `r+2`, at `n = m^(r+3)+1` and `q = m^(r+2)`, no sequence of
   length `r+3` is free, so the standard basis is sharp. This covers every rank `R ≥ 2`.
   `cubeDip2` is the rank-two case, `n = m³+1` and `q = m²`.
5. `peakTriple`. In rank `R = r+2` with `q = m^R`, the values of `D_q` at
   `n = m^(R+1)-1`, `m^(R+1)`, `m^(R+1)+1` are `R+1`, `R+2`, `R+1`.
6. `leftFree` and `leftNeighbour`. In rank two at `n = m³-1`, the sequence `(n-m, n-m²)`,
   `(1,0)`, `(0,1)` is free with `q = m²-1` (extra column first). No sequence of length 3 is free
   with `q = m²`. So `m²-1` is the largest `q` with a free sequence of length 3 there.

These are not proved here. Rank one is left out: Step 5 below needs `R ≥ 2`, and the source
study says the drop does not happen in rank one. That claim is not checked here. Nothing is
proved about other moduli near the peak, about sequences longer than these, about the rank-two
rule "free at `n = mq` exactly when `q ≤ (m-1)m` or `q = m²`", or about the left neighbour in
rank three or more. Nothing here bears on whether the results are new.

**Route.** The cliff follows the five steps of the hand proof in the study, with one change.
The hand proof's Step 1 counts code elements in windows to show that every coordinate of the
kernel generator is a unit. Here Step 1 is replaced by `rigid`: for every column, the other `R`
columns are independent modulo `n`. If they were not, they would span a proper subgroup. If the
left-out column lies in that subgroup, two shifted copies of the box `[0,n) × [0,t)^R` have
disjoint images, and the packing bound `pack` fails. If it does not, `m·t = -1` forces the gaps
in each fibre to be at least `t+1`, and `pack` with gap `t+1` fails. Steps 2 to 4 then follow the
hand proof. Step 2 counts, fibre by fibre, the intervals `[a, a+t)` and the end points `a+t`
as disjoint subsets of `ℤ/n`. Step 5 uses two mean-value bounds and one Bernoulli bound
(`mv1`, `mv2`, `bern`) in place of the exponential estimate.
-/

-- The definitions and lemmas from here down to `basis` are copied verbatim from
-- interval_weighted_davenport_peak/IntervalWeightedDavenportPeak.lean (math0 pull request 251).
abbrev V (r q : Nat) := Fin r → Fin q
variable {r k n m q : Nat} {A B : Type}
def cons (x : A) (y : Fin k → A) : Fin (k+1) → A := Fin.cases x y
theorem eta (x : Fin (k+1) → A) : cons (x 0) (fun i => x i.succ) = x := by
  funext i; cases i using Fin.cases <;> rfl

structure Count (A : Type) (n : Nat) where
  xs : List A
  size : xs.length = n
  nd : xs.Nodup
  all : ∀ x, x ∈ xs
theorem Count.bound (a : Count A m) (b : Count B n) (f : A → B)
    (h : Function.Injective f) : m ≤ n := by
  have d : (a.xs.map f).Nodup := List.Pairwise.map f (fun _ _ e u => e (h u)) a.nd
  simpa [a.size,b.size] using d.length_le_of_subset (l₂ := b.xs) (fun x _ => b.all x)

def extend (a : Count A n) (f : Fin q → A → B)
    (inj : ∀ i j x y, f i x = f j y → i = j ∧ x = y)
    (sur : ∀ z, ∃ i x, f i x = z) : Count B (q*n) where
  xs := (List.finRange q).flatMap fun i => a.xs.map (f i)
  size := by simp [List.length_flatMap, List.map_const', List.sum_replicate_nat, a.size]
  nd := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => List.Pairwise.map _ (fun x y e u => e (inj i i x y u).2) a.nd,
      List.Pairwise.imp ?_ (List.nodup_finRange q)⟩
    intro i j h x hx y hy
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact fun u => h (inj i j s t u).1
  all := by
    intro z; obtain ⟨i,x,rfl⟩ := sur z
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨x,a.all x,rfl⟩⟩
def pairs (q : Nat) (a : Count A n) : Count (Fin q × A) (q*n) :=
  extend a Prod.mk (by simp) (fun z => ⟨z.1,z.2,rfl⟩)
def box (q : Nat) : (r : Nat) → Count (V r q) (q^r)
  | 0 => ⟨[Fin.elim0],rfl,by simp,fun x => List.mem_singleton.mpr (funext fun i => i.elim0)⟩
  | r+1 => by
    rw [Nat.pow_succ,Nat.mul_comm]
    refine extend (box q r) cons ?_ (fun z => ⟨_,_,eta z⟩)
    exact fun _ _ _ _ h => ⟨congrFun h 0,funext fun i => congrFun h i.succ⟩

theorem leastAt (f : A → B) (t : A → Nat) (x : A) :
    ∃ y, f y = f x ∧ ∀ z, f z = f x → t y ≤ t z := by
  by_cases h : ∀ z, f z = f x → t x ≤ t z
  · exact ⟨x,rfl,h⟩
  · obtain ⟨z,hz⟩ := Classical.not_forall.mp h
    have u : f z = f x := by exact Classical.byContradiction fun e => hz fun a => (e a).elim
    have : t z < t x := Nat.lt_of_not_ge (fun e => hz fun _ => e)
    rw [← u]; exact leastAt f t z
termination_by t x

theorem pack (a : Count A k) (b : Count B r) (hq : 0 < q) (hn : q ≤ n)
    (f : Fin n × A → B)
    (gap : ∀ x y, f x = f y → x ≠ y → x.1.val ≤ y.1.val →
      x.1.val + q ≤ y.1.val ∧ y.1.val + q ≤ x.1.val + n) : n*k ≤ n/q*r := by
  let t := fun x : Fin n × A => x.1.val
  let z := fun x => Classical.choose (leastAt f t x)
  have hz (x) : f (z x) = f x ∧ ∀ y, f y = f x → t (z x) ≤ t y :=
    Classical.choose_spec (leastAt f t x)
  have top (x) : (t x - t (z x))/q < n/q := by
    apply (Nat.lt_div_iff_mul_lt hq).mpr
    have u := Nat.div_mul_le_self (t x - t (z x)) q
    by_cases e : z x = x
    · have eq := congrArg t e; omega
    · have v := (gap _ _ (hz x).1 e ((hz x).2 x rfl)).2
      change t x + q ≤ t (z x) + n at v; omega
  apply (pairs n a).bound (pairs (n/q) b) (fun x => (⟨_,top x⟩,f x))
  intro x y h
  have e : f x = f y := congrArg Prod.snd h
  have d : (t x - t (z x))/q = (t y - t (z y))/q := congrArg (fun p => p.1.val) h
  have u := (hz x).2 (z y) ((hz y).1.trans e.symm)
  have v := (hz y).2 (z x) ((hz x).1.trans e)
  have w := (hz x).2 x rfl
  have s := (hz y).2 y rfl
  have l := Nat.div_add_mod (t x - t (z x)) q; rw [d] at l
  have p := Nat.div_add_mod (t y - t (z y)) q
  have c := Nat.mod_lt (t x - t (z x)) hq
  have j := Nat.mod_lt (t y - t (z y)) hq
  apply Classical.byContradiction; intro ne
  rcases Nat.le_total (t x) (t y) with le|le
  · have g : t x + q ≤ t y := (gap _ _ e ne le).1; omega
  · have g : t y + q ≤ t x := (gap _ _ e.symm (Ne.symm ne) le).1; omega

abbrev Cols (k r : Nat) := Fin k → Fin r → Nat
def dot (s : Cols k r) (x : V k q) (i : Fin r) := Fin.foldr k (fun j z => (x j).val * s j i + z) 0
def Free (n q : Nat) (s : Cols k r) :=
  ∀ x y : V k q, (∀ i, dot s x i % n = dot s y i % n) → x = y
def Sharp (n q : Nat) (s : Cols k r) := Free n q s ∧ ∀ w : Cols (k+1) r, ¬ Free n q w
theorem cancelMod {a b c : Nat} (h : (c+a)%n = (c+b)%n) : a%n = b%n := by
  obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩

theorem orbit (hq : 0 < q) (hn : q ≤ n) (s : Cols (k+1) (r+1))
    (h : Free n q s) : q^k ≤ n/q*n^r := by
  let w : Cols k (r+1) := fun j => s j.succ
  let f := fun (a : Nat) (x : V k q) (i : Fin (r+1)) => (a*s 0 i + dot w x i)%n
  have near (a b) (x y) (e : f a x = f b y) (l : a ≤ b) (u : b < a+q) :
      a = b ∧ x = y := by
    have p := h (cons ⟨0,hq⟩ x) (cons ⟨b-a,by omega⟩ y) (by
      intro i
      simp only [dot, Fin.foldr_succ, cons, Fin.cases_zero, Fin.cases_succ, Nat.zero_mul, Nat.zero_add]
      apply cancelMod (c := a*s 0 i)
      rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le l]
      exact congrFun e i)
    have d : 0 = b-a := congrArg (fun z => (z 0).val) p
    exact ⟨by omega, funext fun i => congrFun p i.succ⟩
  have pos := Nat.lt_of_lt_of_le hq hn
  have bnd : n*q^k ≤ n/q*n^(r+1) := by
    apply pack (box q k) (box n (r+1)) hq hn (fun x i => ⟨f x.1.val x.2 i,Nat.mod_lt _ pos⟩)
    rintro ⟨a,x⟩ ⟨b,y⟩ he ne le
    have e : f a.val x = f b.val y := funext fun i => congrArg Fin.val (congrFun he i)
    change a.val + q ≤ b.val ∧ b.val + q ≤ a.val + n
    constructor
    · apply Nat.le_of_not_gt; intro u
      obtain ⟨d,g⟩ := near _ _ _ _ e le u
      exact ne (Prod.ext (Fin.ext d) g)
    · have z : f (a.val+n) x = f a.val x := by
        funext i; simp [f,Nat.add_mul,Nat.add_assoc,Nat.add_comm]
      exact Nat.le_of_not_gt fun u => by
        have d := (near _ _ _ _ (e.symm.trans z.symm) (by omega) u).1
        omega
  rw [Nat.pow_succ',Nat.mul_left_comm (n/q)] at bnd
  exact Nat.le_of_mul_le_mul_left bnd pos

def axes (r : Nat) : Cols r r := fun j i => if j = i then 1 else 0
theorem pick (x : V r q) (i : Fin r) : dot (axes r) x i = (x i).val := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    have z : Fin.foldr r (fun _ a => a) 0 = 0 := by
      clear ih x i; induction r <;> simp_all [Fin.foldr_succ]
    cases i using Fin.cases with
    | zero => simp [dot,axes,Fin.foldr_succ,Fin.succ_ne_zero,z]
    | succ i =>
      simpa [dot,axes,Fin.foldr_succ,Fin.succ_inj,Ne.symm (Fin.succ_ne_zero i)]
        using ih (fun j => x j.succ) i
theorem basis (h : q ≤ n) : Free n q (axes r) := by
  intro x y e; funext i
  have lt (z : V r q) := Nat.lt_of_lt_of_le (z i).isLt h
  exact Fin.ext (by simpa only [pick,Nat.mod_eq_of_lt (lt x),Nat.mod_eq_of_lt (lt y)] using e i)

/-! ## The tiling witness, the peak and the plateau below it (T1 to T3) -/

def cubeTower (m r : Nat) : Cols (r+2) (r+1) := cons (fun i => m^(i.val+1)) (axes (r+1))

theorem towerFree (hm : 2 ≤ m) (eq : q = m^(r+1)) : Free (m*q) q (cubeTower m r) := by
  intro x y h
  let a := fun (z : V (r+2) q) (i : Fin (r+1)) => (z 0).val * m^(i.val+1)
  have value (z : V (r+2) q) (i) : dot (cubeTower m r) z i = a z i + (z i.succ).val := by
    rw [← pick (fun j => z j.succ) i]
    simp only [dot,cubeTower,cons,Fin.foldr_succ,Fin.cases_zero,Fin.cases_succ,a]
  simp only [value] at h
  have readD (i) (e : a x i % q = a y i % q) :
      x i.succ = y i.succ ∧ a x i % (m*q) = a y i % (m*q) := by
    have d := congrArg (· % q) (h i)
    simp only [Nat.mod_mul_left_mod] at d
    rw [← Nat.mod_add_mod, e, Nat.mod_add_mod] at d
    have u : x i.succ = y i.succ := Fin.ext (by
      simpa only [Nat.mod_eq_of_lt (x i.succ).isLt,Nat.mod_eq_of_lt (y i.succ).isLt] using cancelMod d)
    have v := h i; rw [u,Nat.add_comm (a x i),Nat.add_comm (a y i)] at v
    exact ⟨u,cancelMod v⟩
  have step (i) : x (Fin.succ i) = y i.succ ∧ a x i % (m*q) = a y i % (m*q) := by
    induction i using Fin.reverseInduction with
    | last => apply readD; simp [a,eq]
    | cast i ih =>
      apply readD
      have t (z) : a z i.succ = m * a z i.castSucc := by
        simp only [a,Fin.val_succ,Fin.val_castSucc,Nat.pow_succ]; ac_rfl
      have v := ih.2
      rw [t,t,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at v
      exact Nat.eq_of_mul_eq_mul_left (by omega) v
  funext i; cases i using Fin.cases with
  | succ j => exact (step j).1
  | zero =>
    have lt (z : V (r+2) q) : a z 0 < m*q := by
      simp only [a,Fin.val_zero,Nat.zero_add,Nat.pow_one,Nat.mul_comm m q]
      exact Nat.mul_lt_mul_of_pos_right (z 0).isLt (by omega)
    have e := (step 0).2; rw [Nat.mod_eq_of_lt (lt x),Nat.mod_eq_of_lt (lt y)] at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by simp; omega : 0 < m^((0 : Fin (r+1)).val+1)) e)

theorem cubeFree (hm : 2 ≤ m) : Free (m^(r+2)) (m^(r+1)) (cubeTower m r) := by
  rw [Nat.pow_succ']; exact towerFree hm rfl

theorem cubePeak (hm : 2 ≤ m) : Sharp (m^(r+2)) (m^(r+1)) (cubeTower m r) := by
  refine ⟨cubeFree hm,fun w h => ?_⟩
  have hn : m^(r+2) = m*m^(r+1) := Nat.pow_succ'
  generalize hq' : m^(r+1) = q at h hn
  have hq : 1 < q := hq' ▸ Nat.one_lt_pow (by omega) (by omega)
  rw [hn] at h
  have v := orbit (by omega) (Nat.le_mul_of_pos_left q (by omega)) w h
  rw [Nat.mul_div_cancel _ (by omega),Nat.mul_pow,← Nat.mul_assoc,← Nat.pow_succ',hq',← Nat.pow_succ'] at v
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right hq (Nat.lt_succ_self _)) v

theorem cubeBelow (hm : 2 ≤ m) (lo : m^(r+1) ≤ n) (hi : n < m^(r+2)) :
    Sharp n (m^(r+1)) (axes (r+1)) := by
  have hq : 0 < m^(r+1) := Nat.pow_pos (by omega)
  refine ⟨basis lo,fun w h => ?_⟩
  have v0 := orbit hq lo w h
  have e : (m-1)*m^r < m^(r+1) := by
    rw [Nat.pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  rw [Nat.pow_succ'] at hi
  generalize hq' : m^(r+1) = q at hq hi v0 e
  have u : n/q ≤ m-1 := Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hq).mpr hi)
  have v := Nat.le_trans v0 (Nat.mul_le_mul u (Nat.pow_le_pow_left (Nat.le_of_lt hi) r))
  rw [Nat.mul_pow,← Nat.mul_assoc] at v
  have := Nat.mul_lt_mul_of_pos_right e (Nat.pow_pos (n := r) hq)
  rw [← Nat.pow_succ'] at this
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt v this)

/-! ## Linear forms, column removal and digit maps -/

def lin (s : Cols k r) (z : Fin k → Nat) (i : Fin r) : Nat := Fin.foldr k (fun j a => z j * s j i + a) 0

theorem lin_succ (s : Cols (k+1) r) (z : Fin (k+1) → Nat) (i) :
    lin s z i = z 0 * s 0 i + lin (fun j => s j.succ) (fun j => z j.succ) i := by
  simp only [lin, Fin.foldr_succ]

theorem lin_add (s : Cols k r) (z z' : Fin k → Nat) (i) :
    lin s (fun j => z j + z' j) i = lin s z i + lin s z' i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lin_succ, lin_succ s z, lin_succ s z', ih, Nat.add_mul]; omega

theorem lin_mul (s : Cols k r) (a : Nat) (z : Fin k → Nat) (i) :
    lin s (fun j => a * z j) i = a * lin s z i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lin_succ, lin_succ s z, ih, Nat.mul_add, Nat.mul_assoc]

theorem lin_mod (s : Cols k r) (z z' : Fin k → Nat) (h : ∀ j, z j % n = z' j % n) (i) :
    lin s z i % n = lin s z' i % n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lin_succ, lin_succ s z', Nat.add_mod, Nat.mul_mod, h 0, ← Nat.mul_mod,
      ih (fun j => s j.succ) (fun j => z j.succ) (fun j => z' j.succ) (fun j => h j.succ), ← Nat.add_mod]

def skip (j : Fin (k+1)) (l : Fin k) : Fin (k+1) :=
  if l.val < j.val then ⟨l.val, by omega⟩ else ⟨l.val+1, by omega⟩

def ins (j : Fin (k+1)) (a : A) (y : Fin k → A) (l : Fin (k+1)) : A :=
  if h : l.val < j.val then y ⟨l.val, by omega⟩
  else if h' : l.val = j.val then a else y ⟨l.val - 1, by omega⟩

theorem skip_val (j : Fin (k+1)) (l : Fin k) :
    (skip j l).val = if l.val < j.val then l.val else l.val + 1 := by
  unfold skip; split <;> rfl

theorem ins_self (j : Fin (k+1)) (a : A) (y : Fin k → A) : ins j a y j = a := by
  simp [ins]

theorem ins_skip (j : Fin (k+1)) (a : A) (y : Fin k → A) (l : Fin k) : ins j a y (skip j l) = y l := by
  by_cases h : l.val < j.val
  · have hs : skip j l = ⟨l.val, by omega⟩ := Fin.ext (by rw [skip_val]; simp [h])
    rw [hs]; simp [ins, h]
  · have hs : skip j l = ⟨l.val+1, by omega⟩ := Fin.ext (by rw [skip_val]; simp [h])
    rw [hs]; simp [ins, show ¬ l.val+1 < j.val by omega, show l.val+1 ≠ j.val by omega]

theorem skip_cover (j l : Fin (k+1)) : l = j ∨ ∃ l', skip j l' = l := by
  by_cases e : l = j
  · exact Or.inl e
  refine Or.inr ?_
  have e' : l.val ≠ j.val := fun h => e (Fin.ext h)
  by_cases h : l.val < j.val
  · exact ⟨⟨l.val, by omega⟩, Fin.ext (by rw [skip_val]; simp [h])⟩
  · exact ⟨⟨l.val - 1, by omega⟩, Fin.ext (by rw [skip_val]; simp only; split <;> omega)⟩

theorem skip_zero (l : Fin k) : skip 0 l = l.succ := Fin.ext (by rw [skip_val]; simp)

theorem skip_succ_zero (j : Fin (k+1)) : skip j.succ 0 = 0 := Fin.ext (by rw [skip_val]; simp)

theorem skip_succ_succ (j : Fin (k+1)) (l : Fin k) : skip j.succ l.succ = (skip j l).succ :=
  Fin.ext (by rw [skip_val]; simp only [Fin.val_succ, skip_val]; split <;> split <;> omega)

theorem lin_skip : ∀ {k : Nat} (s : Cols (k+1) r) (z : Fin (k+1) → Nat) (j : Fin (k+1)) (i : Fin r),
    lin s z i = z j * s j i + lin (fun l => s (skip j l)) (fun l => z (skip j l)) i
  | 0, s, z, j, i => by
    have : j = 0 := Fin.ext (by omega)
    subst this; rw [lin_succ]; rfl
  | k+1, s, z, j, i => by
    cases j using Fin.cases with
    | zero => rw [lin_succ]; simp only [skip_zero]
    | succ j =>
      rw [lin_succ, lin_skip (fun l => s l.succ) (fun l => z l.succ) j i,
        lin_succ (fun l => s (skip j.succ l))]
      simp only [skip_succ_zero, skip_succ_succ]; omega

theorem dot_lin (s : Cols k r) (x : V k q) (i : Fin r) : dot s x i = lin s (fun j => (x j).val) i := rfl

/-- The digit map with one long coordinate `a` on column `c` and short digits on the columns `w`. -/
def ev (n : Nat) (c : Fin r → Nat) (w : Cols k r) (a : Nat) (y : V k q) (i : Fin r) : Nat :=
  (a * c i + lin w (fun l => (y l).val) i) % n

def Dig (n q : Nat) (c : Fin r → Nat) (w : Cols k r) : Prop :=
  ∀ (a b : Fin q) (x y : V k q), (∀ i, ev n c w a.val x i = ev n c w b.val y i) → a = b ∧ x = y

theorem digOf {s : Cols (k+1) r} (F : Free n q s) (j : Fin (k+1)) :
    Dig n q (s j) (fun l => s (skip j l)) := by
  intro a b x y h
  have e := F (ins j a x) (ins j b y) (fun i => by
    rw [dot_lin, dot_lin, lin_skip _ _ j, lin_skip _ _ j]
    simp only [ins_self, ins_skip]; exact h i)
  refine ⟨by simpa [ins_self] using congrFun e j, funext fun l => ?_⟩
  simpa [ins_skip] using congrFun e (skip j l)

theorem gapD {c : Fin r → Nat} {w : Cols k r} (D : Dig n q c w) (hq : 0 < q)
    (x y : Fin n × V k q) (e : ∀ i, ev n c w x.1.val x.2 i = ev n c w y.1.val y.2 i) (ne : x ≠ y)
    (le : x.1.val ≤ y.1.val) : x.1.val + q ≤ y.1.val ∧ y.1.val + q ≤ x.1.val + n := by
  have near (a b) (x y : V k q) (e : ∀ i, ev n c w a x i = ev n c w b y i) (l : a ≤ b) (u : b < a+q) :
      a = b ∧ x = y := by
    have p := D ⟨0,hq⟩ ⟨b-a,by omega⟩ x y (by
      intro i; unfold ev; simp only [Nat.zero_mul, Nat.zero_add]
      apply cancelMod (c := a*c i)
      rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le l]
      exact e i)
    have d : 0 = b-a := congrArg Fin.val p.1
    exact ⟨by omega, p.2⟩
  obtain ⟨⟨a,ha⟩,x⟩ := x; obtain ⟨⟨b,hb⟩,y⟩ := y
  simp only at e le ⊢
  constructor
  · apply Nat.le_of_not_gt; intro u
    obtain ⟨d,g⟩ := near _ _ _ _ e le u
    subst d; exact ne (Prod.ext rfl g)
  · have z (i) : ev n c w (a+n) x i = ev n c w a x i := by
      simp [ev,Nat.add_mul,Nat.add_assoc,Nat.add_comm]
    exact Nat.le_of_not_gt fun u => by
      have d := (near _ _ _ _ (fun i => (e i).symm.trans (z i).symm) (by omega) u).1
      omega

/-! ## Counting with lists -/

theorem Count.listBound (N : Count B m) (L : List A) (nd : L.Nodup) (g : A → B)
    (inj : ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y) : L.length ≤ m := by
  have d : (L.map g).Nodup :=
    List.Pairwise.map g (fun _ _ h => h)
      (List.Pairwise.imp_of_mem (fun hx hy ne e => ne (inj _ hx _ hy e)) nd)
  simpa [N.size] using d.length_le_of_subset (l₂ := N.xs) (fun x _ => N.all x)

def opt (a : Count A n) : Count (Option A) (n+1) where
  xs := none :: a.xs.map some
  size := by simp [a.size]
  nd := List.nodup_cons.mpr ⟨by simp, List.Pairwise.map _ (fun _ _ e u => e (Option.some.inj u)) a.nd⟩
  all := fun x => by cases x <;> simp [a.all]

noncomputable def cnt (L : List A) (P : A → Prop) : Nat :=
  (L.filter fun x => @decide (P x) (Classical.propDecidable _)).length

theorem cnt_pos {P : A → Prop} {x : A} (h : P x) (L : List A) : cnt (x :: L) P = cnt L P + 1 := by
  unfold cnt; rw [List.filter_cons_of_pos (by simpa using h)]; rfl

theorem cnt_neg {P : A → Prop} {x : A} (h : ¬ P x) (L : List A) : cnt (x :: L) P = cnt L P := by
  unfold cnt; rw [List.filter_cons_of_neg (by simpa using h)]

theorem cnt_cons (P : A → Prop) (x : A) (L : List A) : cnt (x :: L) P = cnt [x] P + cnt L P := by
  by_cases h : P x
  · rw [cnt_pos h, cnt_pos h]; simp [cnt]; omega
  · rw [cnt_neg h, cnt_neg h]; simp [cnt]

theorem cnt_zero (L : List A) (P : A → Prop) (h : ∀ x ∈ L, ¬ P x) : cnt L P = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [cnt_neg (h x (List.mem_cons_self ..))]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem cnt_split (L : List A) (P Q : A → Prop) :
    cnt L P = cnt L (fun x => P x ∧ Q x) + cnt L (fun x => P x ∧ ¬ Q x) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hp : P x
    · by_cases hq : Q x
      · rw [cnt_pos hp, cnt_pos (P := fun x => P x ∧ Q x) ⟨hp,hq⟩,
          cnt_neg (P := fun x => P x ∧ ¬ Q x) (fun h => h.2 hq), ih]; omega
      · rw [cnt_pos hp, cnt_neg (P := fun x => P x ∧ Q x) (fun h => hq h.2),
          cnt_pos (P := fun x => P x ∧ ¬ Q x) ⟨hp,hq⟩, ih]; omega
    · rw [cnt_neg hp, cnt_neg (P := fun x => P x ∧ Q x) (fun h => hp h.1),
        cnt_neg (P := fun x => P x ∧ ¬ Q x) (fun h => hp h.1), ih]

theorem cnt_filter (L : List A) (P Q : A → Prop) :
    cnt (L.filter fun x => @decide (P x) (Classical.propDecidable _)) Q = cnt L (fun x => P x ∧ Q x) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hp : P x
    · rw [List.filter_cons_of_pos (by simpa using hp)]
      by_cases hq : Q x
      · rw [cnt_pos hq, cnt_pos (P := fun x => P x ∧ Q x) ⟨hp,hq⟩, ih]
      · rw [cnt_neg hq, cnt_neg (P := fun x => P x ∧ Q x) (fun h => hq h.2), ih]
    · rw [List.filter_cons_of_neg (by simpa using hp), cnt_neg (P := fun x => P x ∧ Q x) (fun h => hp h.1), ih]

theorem cnt_true (L : List A) : cnt L (fun _ => True) = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [cnt_pos trivial, ih]; rfl

theorem sum_add (l : List B) (g h : B → Nat) :
    (l.map fun v => g v + h v).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_mul (l : List B) (a : Nat) (g : B → Nat) : (l.map fun v => a * g v).sum = a * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_const (l : List B) (a : Nat) : (l.map fun _ => a).sum = l.length * a := by
  induction l with
  | nil => simp
  | cons v l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem sum_le (l : List B) (g h : B → Nat) (H : ∀ v ∈ l, g v ≤ h v) : (l.map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (H v (List.mem_cons_self ..)) (ih fun u hu => H u (List.mem_cons_of_mem _ hu))

theorem sum_zero (l : List B) (g : B → Nat) (H : ∀ v ∈ l, g v = 0) : (l.map g).sum = 0 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, H v (List.mem_cons_self ..),
      ih fun u hu => H u (List.mem_cons_of_mem _ hu)]

theorem fiberSum (N : Count B m) (f : A → B) (P : A → Prop) (L : List A) :
    (N.xs.map fun v => cnt L (fun x => f x = v ∧ P x)).sum = cnt L P := by
  induction L with
  | nil => exact sum_zero _ _ (fun _ _ => rfl)
  | cons x L ih =>
    have one : ∀ l : List B, l.Nodup → f x ∈ l →
        (l.map fun v => cnt [x] (fun y => f y = v ∧ P y)).sum = cnt [x] P := by
      intro l nd hx
      induction l with
      | nil => simp at hx
      | cons v l ihl =>
        obtain ⟨nv, nd⟩ := List.nodup_cons.mp nd
        simp only [List.map_cons, List.sum_cons]
        by_cases hv : f x = v
        · subst hv
          rw [sum_zero l _ (fun u hu => cnt_neg (P := fun y => f y = u ∧ P y) (fun h => nv (h.1 ▸ hu)) [])]
          by_cases hp : P x
          · rw [cnt_pos (P := fun y => f y = f x ∧ P y) ⟨rfl,hp⟩, cnt_pos hp]; rfl
          · rw [cnt_neg (P := fun y => f y = f x ∧ P y) (fun h => hp h.2), cnt_neg hp]; rfl
        · rw [cnt_neg (P := fun y => f y = v ∧ P y) (fun h => hv h.1), ihl nd
            ((List.mem_cons.mp hx).resolve_left hv)]; exact Nat.zero_add _
    rw [show (fun v => cnt (x :: L) (fun y => f y = v ∧ P y)) =
        (fun v => cnt [x] (fun y => f y = v ∧ P y) + cnt L (fun y => f y = v ∧ P y)) from
        funext fun v => cnt_cons _ x L, sum_add, one N.xs N.nd (N.all _), ih, ← cnt_cons]

theorem flatBound (L : List A) (nd : L.Nodup) (len : A → Nat) (g : A → Nat → Nat)
    (hg : ∀ x ∈ L, ∀ i < len x, g x i < n)
    (inj : ∀ x ∈ L, ∀ y ∈ L, ∀ i < len x, ∀ j < len y, g x i = g y j → x = y ∧ i = j) :
    (L.map len).sum ≤ n := by
  let M := L.flatMap fun x => (List.range (len x)).map (g x)
  have nd' : M.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x hx => ?_, ?_⟩
    · refine List.Pairwise.map (g x) (R := fun i j => i < len x ∧ j < len x ∧ i ≠ j) ?_
        (List.Pairwise.imp_of_mem (fun hi hj ne => ⟨List.mem_range.mp hi, List.mem_range.mp hj, ne⟩)
          List.nodup_range)
      intro i j ⟨hi, hj, ne⟩ e; exact ne (inj x hx x hx i hi j hj e).2
    · refine List.Pairwise.imp_of_mem ?_ nd
      intro x y hx hy ne a ha b hb e
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      exact ne (inj x hx y hy i (List.mem_range.mp hi) j (List.mem_range.mp hj) e).1
  have sub : M ⊆ List.range n := fun a ha => by
    obtain ⟨x,hx,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (hg x hx i (List.mem_range.mp hi))
  have := nd'.length_le_of_subset sub
  simpa [M, List.length_flatMap] using this

noncomputable def sel (P : Prop) (a b : Nat) : Nat := @ite _ P (Classical.propDecidable P) a b

theorem sum_sel (L : List A) (Q : A → Prop) (t : Nat) :
    (L.map fun x => sel (Q x) t (t+1)).sum = t * L.length + cnt L (fun x => ¬ Q x) := by
  induction L with
  | nil => simp [cnt]
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]
    by_cases h : Q x
    · rw [cnt_neg (P := fun x => ¬ Q x) (fun u => u h)]; simp [sel, h]; omega
    · rw [cnt_pos (P := fun x => ¬ Q x) h]; simp [sel, h]; omega

/-! ## The inequalities of Step 5 -/

theorem mv1 (a e : Nat) : ∀ j, (a+e)^(j+1) ≤ a^(j+1) + (j+1)*e*(a+e)^j
  | 0 => by simp
  | j+1 => by
    have ih := mv1 a e j
    have p := Nat.pow_le_pow_left (Nat.le_add_right a e) (j+1)
    have q1 : (a+e)^(j+1+1) = (a+e)*((a+e)*(a+e)^j) := by rw [Nat.pow_succ', Nat.pow_succ']
    have q2 : a^(j+1+1) = a*a^(j+1) := Nat.pow_succ'
    have q3 : (a+e)^(j+1) = (a+e)*(a+e)^j := Nat.pow_succ'
    rw [q1, q2, q3]; rw [q3] at ih p
    generalize (a+e)^j = B at *; generalize a^(j+1) = Q at *
    have h1 := Nat.mul_le_mul_left (a+e) ih
    have h2 := Nat.mul_le_mul_left e p
    have r1 : (a+e)*(Q + (j+1)*e*B) = a*Q + e*Q + (j+1)*e*((a+e)*B) := by grind
    have r2 : (j+1+1)*e*((a+e)*B) = (j+1)*e*((a+e)*B) + e*((a+e)*B) := by grind
    omega

theorem mv2 (a e : Nat) : ∀ j, a^(j+1) + (j+1)*e*a^j ≤ (a+e)^(j+1)
  | 0 => by simp
  | j+1 => by
    have ih := mv2 a e j
    have q1 : (a+e)^(j+1+1) = (a+e)*(a+e)^(j+1) := Nat.pow_succ'
    have q2 : a^(j+1+1) = a*(a*a^j) := by rw [Nat.pow_succ', Nat.pow_succ']
    have q3 : a^(j+1) = a*a^j := Nat.pow_succ'
    rw [q1, q2, q3]; rw [q3] at ih
    generalize a^j = B at *; generalize (a+e)^(j+1) = Q at *
    have h1 := Nat.mul_le_mul_left (a+e) ih
    have h2 := Nat.mul_le_mul_left ((j+1)*e) (Nat.mul_le_mul_right B (Nat.le_add_right a e))
    have r1 : (a+e)*(a*B + (j+1)*e*B) = a*(a*B) + e*(a*B) + (j+1)*e*((a+e)*B) := by grind
    have r2 : (j+1+1)*e*(a*B) = (j+1)*e*(a*B) + e*(a*B) := by grind
    omega

theorem bern (c : Nat) : ∀ j Z, (Z + j*c + c)^j * Z ≤ (Z + j*c)^(j+1)
  | 0, Z => by simp
  | j+1, Z => by
    have ih := bern c j (Z+c)
    have e1 : Z + c + j*c = Z + (j+1)*c := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e1] at ih
    generalize hY : Z + (j+1)*c = Y at ih ⊢
    have zy : Z ≤ Y := by omega
    -- (Y+c)^(j+1) * Z = (Y+c)^j * ((Y+c)*Z) ≤ (Y+c)^j * (Y*(Z+c)) = Y * ((Y+c)^j*(Z+c)) ≤ Y*Y^(j+1)
    have s1 : (Y+c)*Z ≤ Y*(Z+c) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm c Z]; exact Nat.add_le_add_left (Nat.mul_le_mul_right c zy) _
    calc (Y+c)^(j+1) * Z = (Y+c)^j * ((Y+c)*Z) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (Y+c)^j * (Y*(Z+c)) := Nat.mul_le_mul_left _ s1
      _ = Y * ((Y+c)^j*(Z+c)) := by rw [Nat.mul_left_comm]
      _ ≤ Y * Y^(j+1) := Nat.mul_le_mul_left _ ih
      _ = Y^(j+1+1) := Nat.pow_succ'.symm

theorem C2 (X j : Nat) (h : 2*j+1 < X) : (X+1)^(j+1) < 2*X^(j+1) := by
  have F1 := mv1 X 1 j
  have B := bern 1 j (X - j)
  rw [Nat.mul_one, Nat.sub_add_cancel (by omega)] at B
  have P : 0 < (X+1)^j := Nat.pow_pos (by omega)
  have u := Nat.mul_lt_mul_of_pos_right (show j+1 < X-j by omega) P
  rw [Nat.mul_comm (X-j)] at u
  rw [Nat.mul_one] at F1
  omega

theorem C1 (p Y j : Nat) (h : (p+1)*(j*(p+2)) < Y) :
    p*(Y+(p+1)+1)^(j+1) + Y^(j+1) < (p+1)*(Y+(p+1))^(j+1) := by
  have F1 := mv1 (Y+(p+1)) 1 j
  have F2 := mv2 Y (p+1) j
  obtain ⟨Z, rfl⟩ : ∃ Z, Y = Z + j*(p+2) := ⟨Y - j*(p+2), by
    have := Nat.le_mul_of_pos_left (j*(p+2)) (show 0 < p+1 by omega); omega⟩
  have B := bern (p+2) j Z
  rw [show Z + j*(p+2) + (p+2) = Z + j*(p+2) + (p+1) + 1 by omega] at B
  rw [Nat.mul_one] at F1
  generalize hW : j*(p+2) = W at *
  generalize hA : (Z + W + (p+1) + 1)^j = A at *
  generalize hQ : (Z + W)^j = Q at *
  have pw1 : (Z + W)^(j+1) = Q*(Z+W) := by rw [← hQ, Nat.pow_succ]
  rw [pw1] at B F2 ⊢
  have pos : 0 < Z + W := by
    have := Nat.le_mul_of_pos_left W (show 0 < p+1 by omega); omega
  -- F3 : p*A < (p+1)*Q
  have F3 : p*A < (p+1)*Q := by
    have hz : p*(Z+W) < (p+1)*Z := by
      have e1 : (p+1)*W = p*W + W := by grind
      have e2 : p*(Z+W) = p*Z + p*W := Nat.mul_add _ _ _
      have e3 : (p+1)*Z = p*Z + Z := by grind
      omega
    have hA0 : 0 < A := hA ▸ Nat.pow_pos (by omega)
    have s1 := Nat.mul_lt_mul_of_pos_right hz hA0
    have s2 := Nat.mul_le_mul_left (p+1) B
    have e4 : p*(Z+W)*A = (p*A)*(Z+W) := by grind
    have e5 : (p+1)*Z*A = (p+1)*(A*Z) := by grind
    have e6 : (p+1)*(Q*(Z+W)) = ((p+1)*Q)*(Z+W) := by grind
    rw [e4, e5] at s1; rw [e6] at s2
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le s1 s2)
  have G1 := Nat.mul_le_mul_left p F1
  have G2 := Nat.mul_lt_mul_of_pos_left F3 (show 0 < j+1 by omega)
  have e7 : p*((Z+W+(p+1))^(j+1) + (j+1)*A) = p*(Z+W+(p+1))^(j+1) + (j+1)*(p*A) := by grind
  have e8 : (j+1)*(p+1)*Q = (j+1)*((p+1)*Q) := by grind
  have e9 : (p+1)*(Z+W+(p+1))^(j+1) = p*(Z+W+(p+1))^(j+1) + (Z+W+(p+1))^(j+1) := by grind
  rw [e7] at G1; rw [e8] at F2; rw [e9]
  omega

/-! ## Step 1: every set of `k+1` columns out of the `k+2` is a basis -/

theorem md_add {a b c d : Nat} (h1 : a % n = b % n) (h2 : c % n = d % n) : (a + c) % n = (b + d) % n := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

theorem md_mul (k : Nat) {a b : Nat} (h : a % n = b % n) : (k * a) % n = (k * b) % n := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

theorem ev_wrap (c : Fin r → Nat) (w : Cols k r) (a : Nat) (y : V k q) (i : Fin r) :
    ev n c w (a + n) y i = ev n c w a y i := by
  simp [ev, Nat.add_mul, Nat.add_assoc, Nat.add_comm]

/-- Step 1 (replacing the window count of the hand proof). If `c, w` are the columns of a free
sequence of length `k+2` at `n = m*t+1`, with `c` the long coordinate, then the columns `w` are
independent modulo `n`. -/
theorem rigid (hm : 2 ≤ m) (ht : 2 ≤ t) (hn : n = m*t+1) {c : Fin (k+1) → Nat} {w : Cols (k+1) (k+1)}
    (D : Dig n t c w)
    (A1 : ¬ n * (2 * t^(k+1)) ≤ m * n^(k+1)) (A2 : ¬ n * t^(k+1) ≤ (m-1) * n^(k+1))
    (z z' : Fin (k+1) → Nat) (hz : ∀ l, z l < n) (hz' : ∀ l, z' l < n)
    (e : ∀ i, lin w z i % n = lin w z' i % n) : z = z' := by
  have n0 : 0 < n := by omega
  have tn : t + 1 ≤ n := by have := Nat.mul_le_mul_right t hm; omega
  apply Classical.byContradiction; intro ne
  -- a vector outside the span of the columns `w`
  have out : ∃ v : Fin (k+1) → Nat, ∀ u : Fin (k+1) → Nat, ¬ ∀ i, lin w u i % n = v i % n := by
    apply Classical.byContradiction; intro all
    have all' (v : Fin (k+1) → Nat) : ∃ u : Fin (k+1) → Nat, ∀ i, lin w u i % n = v i % n :=
      Classical.byContradiction fun h => all ⟨v, fun u hu => h ⟨u, hu⟩⟩
    let ψ := fun (u : V (k+1) n) (i : Fin (k+1)) =>
      (⟨lin w (fun l => (u l).val) i % n, Nat.mod_lt _ n0⟩ : Fin n)
    let σ := fun (v : V (k+1) n) (l : Fin (k+1)) =>
      (⟨Classical.choose (all' (fun i => (v i).val)) l % n, Nat.mod_lt _ n0⟩ : Fin n)
    have hσ (v) : ψ (σ v) = v := by
      funext i; apply Fin.ext
      show lin w (fun l => Classical.choose (all' (fun i => (v i).val)) l % n) i % n = (v i).val
      rw [lin_mod (n := n) _ _ _ (fun l => Nat.mod_mod _ _), Classical.choose_spec (all' _) i,
        Nat.mod_eq_of_lt (v i).isLt]
    let zv : V (k+1) n := fun l => ⟨z l, hz l⟩
    let zv' : V (k+1) n := fun l => ⟨z' l, hz' l⟩
    have hz0 : ψ zv = ψ zv' := funext fun i => Fin.ext (e i)
    have nz : zv ≠ zv' := fun h => ne (funext fun l => congrArg Fin.val (congrFun h l))
    obtain ⟨e0, he0, ne0⟩ : ∃ e0, ψ e0 = ψ zv ∧ e0 ≠ σ (ψ zv) := by
      by_cases h0 : σ (ψ zv) = zv
      · exact ⟨zv', hz0.symm, fun h => nz (h0.symm.trans h.symm)⟩
      · exact ⟨zv, rfl, Ne.symm h0⟩
    have := (opt (box n (k+1))).bound (box n (k+1)) (fun o => o.elim e0 σ) (by
      intro a b h
      cases a with
      | none => cases b with
        | none => rfl
        | some b =>
          exfalso; apply ne0
          have u : b = ψ zv := by rw [← hσ b, ← he0]; exact congrArg ψ h.symm
          rw [← u]; exact h
      | some a => cases b with
        | none =>
          exfalso; apply ne0
          have u : a = ψ zv := by rw [← hσ a, ← he0]; exact congrArg ψ h
          rw [← u]; exact h.symm
        | some b => exact congrArg some (by rw [← hσ a, ← hσ b]; exact congrArg ψ h))
    omega
  obtain ⟨v, hv⟩ := out
  by_cases hc : ∃ u : Fin (k+1) → Nat, ∀ i, lin w u i % n = c i % n
  · -- the image is a proper subgroup containing every value: doubling
    obtain ⟨u, hu⟩ := hc
    have key (a a' : Nat) (y y' : V (k+1) t)
        (h : ∀ i, (ev n c w a y i + v i) % n = ev n c w a' y' i % n) : False := by
      apply hv (fun l => (a' * u l + (y' l).val) + (n-1) * (a * u l + (y l).val))
      intro i
      rw [lin_add, lin_mul, lin_add, lin_add, lin_mul, lin_mul]
      have h' := h i
      unfold ev at h'
      rw [Nat.mod_add_mod, Nat.mod_mod] at h'
      have s1 := md_add (md_add (md_mul a' (hu i)) (rfl : lin w (fun l => (y' l).val) i % n = _))
        (md_mul (n-1) (md_add (md_mul a (hu i)) (rfl : lin w (fun l => (y l).val) i % n = _)))
      rw [s1, md_add h'.symm (rfl : ((n-1) * (a * c i + lin w (fun l => (y l).val) i)) % n = _)]
      have e1 : a * c i + lin w (fun l => (y l).val) i + v i + (n - 1) * (a * c i + lin w (fun l => (y l).val) i)
          = v i + n * (a * c i + lin w (fun l => (y l).val) i) := by
        rw [hn, Nat.add_sub_cancel]; grind
      rw [e1, Nat.add_mul_mod_self_left]
    have P := pack (pairs 2 (box t (k+1))) (box n (k+1)) (by omega : 0 < t) (by omega : t ≤ n)
      (fun x i => ⟨(ev n c w x.1.val x.2.2 i + x.2.1.val * v i) % n, Nat.mod_lt _ n0⟩) (by
        rintro ⟨a,b,y⟩ ⟨a',b',y'⟩ he hne le
        have hi (i) : (ev n c w a.val y i + b.val * v i) % n = (ev n c w a'.val y' i + b'.val * v i) % n :=
          congrArg Fin.val (congrFun he i)
        by_cases hb : b = b'
        · subst hb
          refine gapD D (by omega) (a, y) (a', y') (fun i => ?_) (fun h => hne (by cases h; rfl)) le
          have h := hi i
          rw [Nat.add_comm _ (b.val * v i), Nat.add_comm _ (b.val * v i)] at h
          have := cancelMod h
          unfold ev at this ⊢; rwa [Nat.mod_mod, Nat.mod_mod] at this
        · exfalso
          have hb' : b.val ≠ b'.val := fun h => hb (Fin.ext h)
          have b1 := b.isLt; have b2 := b'.isLt
          by_cases h0 : b.val = 0
          · have h1 : b'.val = 1 := by omega
            exact key a'.val a.val y' y (fun i => by
              have := hi i; rw [h0, h1] at this; simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at this
              exact this.symm)
          · have h1 : b.val = 1 := by omega
            have h2 : b'.val = 0 := by omega
            exact key a.val a'.val y y' (fun i => by
              have := hi i; rw [h1, h2] at this; simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at this
              exact this))
    have hd : n / t = m := by
      rw [hn, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hd] at P
    exact A1 P
  · -- the column `c` is outside the span of `w`: fibres have gaps of at least `t+1`
    have keyB (a : Nat) (y y' : V (k+1) t) (h : ∀ i, ev n c w (a + t) y' i = ev n c w a y i) : False := by
      apply hc
      refine ⟨fun l => m * (y' l).val + (n-1) * (m * (y l).val), fun i => ?_⟩
      rw [lin_add, lin_mul, lin_mul, lin_mul]
      have h' := h i
      unfold ev at h'
      rw [Nat.add_mul, Nat.add_assoc] at h'
      have h2 := md_mul m (cancelMod h')
      have h3 : (c i + m * lin w (fun l => (y l).val) i) % n = (m * lin w (fun l => (y' l).val) i) % n := by
        rw [md_add (rfl : c i % n = _) h2.symm]
        have e1 : c i + m * (t * c i + lin w (fun l => (y' l).val) i)
            = m * lin w (fun l => (y' l).val) i + n * c i := by rw [hn]; grind
        rw [e1, Nat.add_mul_mod_self_left]
      rw [md_add h3.symm (rfl : ((n-1) * (m * lin w (fun l => (y l).val) i)) % n = _)]
      have e2 : c i + m * lin w (fun l => (y l).val) i + (n - 1) * (m * lin w (fun l => (y l).val) i)
          = c i + n * (m * lin w (fun l => (y l).val) i) := by
        rw [hn, Nat.add_sub_cancel]; grind
      rw [e2, Nat.add_mul_mod_self_left]
    have P := pack (box t (k+1)) (box n (k+1)) (by omega : 0 < t+1) tn
      (fun x i => ⟨ev n c w x.1.val x.2 i, Nat.mod_lt _ n0⟩) (by
        rintro ⟨a,y⟩ ⟨a',y'⟩ he hne le
        have hi (i) : ev n c w a.val y i = ev n c w a'.val y' i := congrArg Fin.val (congrFun he i)
        have g := gapD D (by omega) (a,y) (a',y') hi hne le
        simp only at g ⊢
        constructor
        · apply Nat.le_of_not_gt; intro u
          have ee : a.val + t = a'.val := by omega
          exact keyB a.val y y' (fun i => by rw [ee]; exact (hi i).symm)
        · apply Nat.le_of_not_gt; intro u
          have ee : a'.val + t = a.val + n := by omega
          exact keyB a'.val y' y (fun i => by rw [ee, ev_wrap]; exact hi i))
    have hd : n / (t+1) ≤ m - 1 := Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rw [hn, Nat.mul_add, Nat.mul_one]; omega))
    exact A2 (Nat.le_trans P (Nat.mul_le_mul_right _ hd))

/-! ## Steps 2 to 4: almost every fibre is full, and full fibres need one short kernel vector -/

theorem modl (a c L n : Nat) : ((a % n) * c + L) % n = (a * c + L) % n := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem mod2 {a n : Nat} (h : a < n + n) : a % n = a ∨ a % n + n = a := by
  by_cases u : a < n
  · exact Or.inl (Nat.mod_eq_of_lt u)
  · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem sel_lt {P : Prop} {i t : Nat} (h : i < sel P t (t+1)) : i < t ∨ (i = t ∧ ¬ P) := by
  by_cases p : P
  · simp [sel, p] at h; exact Or.inl h
  · simp [sel, p] at h
    by_cases e : i = t
    · exact Or.inr ⟨e, p⟩
    · exact Or.inl (by omega)

theorem fiberArith (hm : 2 ≤ m) (ht : 2 ≤ t) (hn : n = m*t+1) {p s e : Nat} (h : t*p + e ≤ n)
    (hp : p = s + e) : (m-1)*p ≤ (m-1)*(m-1) + s := by
  rcases Nat.lt_or_ge p m with u|u
  · have := Nat.mul_le_mul_left (m-1) (show p ≤ m-1 by omega); omega
  · have v : p = m := by
      apply Nat.le_antisymm _ u; apply Nat.le_of_not_gt; intro w
      have := Nat.mul_le_mul_left t (show m+1 ≤ p by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm t m] at this; omega
    have e1 : t*p = m*t := by rw [v, Nat.mul_comm]
    have e2 : (m-1)*m = (m-1)*(m-1) + (m-1) := by rw [← Nat.mul_succ]; congr 1; omega
    rw [v, e2]; omega

/-- Steps 2 to 4: a free sequence of length `k+2` in rank `k+1` at `n = m*t+1`, `m*d = t`,
forces one of three inequalities, each of which Step 5 rules out. -/
theorem noFree (hm : 2 ≤ m) (ht : 2 ≤ t) (hn : n = m*t+1) (hd : m*d = t) (s : Cols (k+2) (k+1))
    (F : Free n t s)
    (A1 : ¬ n * (2 * t^(k+1)) ≤ m * n^(k+1)) (A2 : ¬ n * t^(k+1) ≤ (m-1) * n^(k+1))
    (A3 : ¬ (m-1) * (n * t^(k+1)) ≤ (m-1) * (m-1) * n^(k+1) + n * ((t-d) * (t-1)^k)) : False := by
  have n0 : 0 < n := by omega
  have t2n : 2*t < n := by have := Nat.mul_le_mul_right t hm; omega
  have rig (j : Fin (k+2)) := rigid hm ht hn (digOf F j) A1 A2
  let c := s 0
  let w : Cols (k+1) (k+1) := fun l => s (skip 0 l)
  have D : Dig n t c w := digOf F 0
  let P := pairs n (box t (k+1))
  let f := fun (x : Fin n × V (k+1) t) (i : Fin (k+1)) => (⟨ev n c w x.1.val x.2 i, Nat.mod_lt _ n0⟩ : Fin n)
  let nx := fun (a : Fin n) => (⟨(a.val + t) % n, Nat.mod_lt _ n0⟩ : Fin n)
  let inS := fun (x : Fin n × V (k+1) t) => ∃ y', f (nx x.1, y') = f x
  have fe {x y} (h : f x = f y) (i) : ev n c w x.1.val x.2 i = ev n c w y.1.val y.2 i :=
    congrArg Fin.val (congrFun h i)
  -- a pair at gap `t` is a kernel vector with first coordinate `t`
  have key (x : Fin n × V (k+1) t) (y' : V (k+1) t) (h : f (nx x.1, y') = f x) (i) :
      (t * c i + lin w (fun l => (y' l).val) i) % n = lin w (fun l => (x.2 l).val) i % n := by
    have h' := fe h i
    simp only [ev, nx] at h'
    rw [modl, Nat.add_mul, Nat.add_assoc] at h'
    exact cancelMod h'
  -- Step 2: in each fibre, the intervals `[a, a+t)` and, at the ends of runs, `a+t` are disjoint
  have fib (v : V (k+1) n) :
      t * cnt P.xs (fun x => f x = v) + cnt P.xs (fun x => f x = v ∧ ¬ inS x) ≤ n := by
    let L := P.xs.filter fun x => @decide (f x = v) (Classical.propDecidable _)
    have hL : ∀ x ∈ L, f x = v := fun x hx => by simpa [L] using (List.mem_filter.mp hx).2
    have ord (x y : Fin n × V (k+1) t) (i j : Nat) (fxy : f x = f y) (ne : x ≠ y) (le : x.1.val ≤ y.1.val)
        (si : i < t ∨ (i = t ∧ ¬ inS x)) (sj : j < t ∨ (j = t ∧ ¬ inS y))
        (e : (x.1.val + i) % n = (y.1.val + j) % n) : False := by
      have g := gapD D (by omega) x y (fe fxy) ne le
      have yl := y.1.isLt
      rw [Nat.mod_eq_of_lt (by omega : x.1.val + i < n)] at e
      rcases mod2 (show y.1.val + j < n + n by omega) with u|u
      · rw [u] at e
        have it : i = t := by omega
        have hx : ¬ inS x := si.elim (fun h => absurd h (by omega)) (fun h => h.2)
        apply hx; refine ⟨y.2, ?_⟩
        have : nx x.1 = y.1 := Fin.ext (by simp only [nx]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [this]; exact fxy.symm
      · have jt : j = t := by omega
        have hy : ¬ inS y := sj.elim (fun h => absurd h (by omega)) (fun h => h.2)
        apply hy; refine ⟨x.2, ?_⟩
        have : nx y.1 = x.1 := Fin.ext (by
          simp only [nx]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        rw [this]; exact fxy
    have b := flatBound (n := n) L (P.nd.filter _) (fun x => sel (inS x) t (t+1))
      (fun x i => (x.1.val + i) % n) (fun _ _ _ _ => Nat.mod_lt _ n0) (by
        intro x hx y hy i hi j hj e
        have si := sel_lt hi; have sj := sel_lt hj
        by_cases hxy : x = y
        · subst hxy; refine ⟨rfl, ?_⟩
          have := cancelMod e
          rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        · exfalso
          have fxy : f x = f y := (hL x hx).trans (hL y hy).symm
          rcases Nat.le_total x.1.val y.1.val with le|le
          · exact ord x y i j fxy hxy le si sj e
          · exact ord y x j i fxy.symm (Ne.symm hxy) le sj si e.symm)
    rw [sum_sel, cnt_filter] at b
    exact b
  have fib2 (v : V (k+1) n) :
      (m-1) * cnt P.xs (fun x => f x = v) ≤ (m-1)*(m-1) + cnt P.xs (fun x => f x = v ∧ inS x) :=
    fiberArith hm ht hn (fib v) (cnt_split P.xs (fun x => f x = v) inS)
  have tot : (m-1) * (n * t^(k+1)) ≤ (m-1)*(m-1)*n^(k+1) + cnt P.xs inS := by
    have S1 := sum_le (box n (k+1)).xs (fun v => (m-1) * cnt P.xs (fun x => f x = v))
      (fun v => (m-1)*(m-1) + cnt P.xs (fun x => f x = v ∧ inS x)) (fun v _ => fib2 v)
    rw [sum_mul, sum_add, sum_const, fiberSum (box n (k+1)) f inS P.xs] at S1
    have S0 : ((box n (k+1)).xs.map fun v => cnt P.xs (fun x => f x = v)).sum = n * t^(k+1) := by
      have := fiberSum (box n (k+1)) f (fun _ => True) P.xs
      simp only [and_true] at this
      rw [this, cnt_true, P.size]
    rw [S0, (box n (k+1)).size, Nat.mul_comm (n^(k+1))] at S1
    exact S1
  -- Steps 3 and 4: the pairs at gap `t` all come from one kernel vector, which is far from the axis
  have sb : cnt P.xs inS ≤ n * ((t-d) * (t-1)^k) := by
    by_cases hS : ∃ x0, inS x0
    · obtain ⟨x0, y0', h0⟩ := hS
      let y0 := x0.2
      have K0 := key x0 y0' h0
      have same (x : Fin n × V (k+1) t) (y' : V (k+1) t) (h : f (nx x.1, y') = f x) (l) :
          (y' l).val + (y0 l).val = (y0' l).val + (x.2 l).val := by
        have K := key x y' h
        have r := rig 0 (fun l => (y' l).val + (y0 l).val) (fun l => (y0' l).val + (x.2 l).val)
          (fun l => by have := (y' l).isLt; have := (y0 l).isLt; omega)
          (fun l => by have := (y0' l).isLt; have := (x.2 l).isLt; omega) (fun i => by
            rw [lin_add, lin_add]
            apply cancelMod (c := t * c i)
            rw [← Nat.add_assoc, ← Nat.add_assoc, md_add (K i) rfl, md_add (K0 i) rfl, Nat.add_comm])
        exact congrFun r l
      have nz (l : Fin (k+1)) : (y0 l).val ≠ (y0' l).val := by
        intro hl
        let Z : Fin (k+2) → Nat := cons t (fun l => (y0' l).val)
        let Z' : Fin (k+2) → Nat := cons 0 (fun l => (y0 l).val)
        have bZ (i) : Z i < n := by
          cases i using Fin.cases with
          | zero => show t < n; omega
          | succ i => show (y0' i).val < n; have := (y0' i).isLt; omega
        have bZ' (i) : Z' i < n := by
          cases i using Fin.cases with
          | zero => show 0 < n; omega
          | succ i => show (y0 i).val < n; have := (y0 i).isLt; omega
        have hZ (i) : lin s Z i % n = lin s Z' i % n := by
          rw [lin_skip s Z 0, lin_skip s Z' 0]
          simp only [Z, Z', cons, Fin.cases_zero, skip_zero, Fin.cases_succ, Nat.zero_mul, Nat.zero_add]
          exact K0 i
        have hZ2 (i) : lin (fun j => s (skip l.succ j)) (fun j => Z (skip l.succ j)) i % n =
            lin (fun j => s (skip l.succ j)) (fun j => Z' (skip l.succ j)) i % n := by
          have := hZ i
          rw [lin_skip s Z l.succ, lin_skip s Z' l.succ] at this
          have zz : Z l.succ = Z' l.succ := by simp [Z, Z', cons, hl]
          rw [zz] at this; exact cancelMod this
        have r := congrFun (rig l.succ _ _ (fun j => bZ _) (fun j => bZ' _) hZ2) 0
        simp only [skip_succ_zero, Z, Z', cons, Fin.cases_zero] at r
        omega
      have far : ∃ l0, t ≤ (m * (y0 l0).val - m * (y0' l0).val) + (m * (y0' l0).val - m * (y0 l0).val) := by
        apply Classical.byContradiction; intro hno
        have lt (l) : (m * (y0 l).val - m * (y0' l).val) + (m * (y0' l).val - m * (y0 l).val) < t :=
          Nat.lt_of_not_ge fun h => hno ⟨l, h⟩
        let u : V (k+1) t := fun l => ⟨m * (y0 l).val - m * (y0' l).val, by have := lt l; omega⟩
        let u' : V (k+1) t := fun l => ⟨m * (y0' l).val - m * (y0 l).val, by have := lt l; omega⟩
        have := D ⟨1, by omega⟩ ⟨0, by omega⟩ u u' (fun i => by
          unfold ev; simp only [Nat.one_mul, Nat.zero_mul, Nat.zero_add]
          have pt : (fun l => m * (y0 l).val + (u' l).val) = (fun l => m * (y0' l).val + (u l).val) :=
            funext fun l => by simp only [u, u']; omega
          have lp : lin w (fun l => m * (y0 l).val + (u' l).val) i =
              lin w (fun l => m * (y0' l).val + (u l).val) i := by rw [pt]
          rw [lin_add, lin_add, lin_mul, lin_mul] at lp
          apply cancelMod (c := m * lin w (fun l => (y0' l).val) i)
          have K1 := md_mul m (K0 i)
          have a1 : m * lin w (fun l => (y0' l).val) i + (c i + lin w (fun l => (u l).val) i)
              = c i + m * lin w (fun l => (y0 l).val) i + lin w (fun l => (u' l).val) i := by omega
          rw [a1, md_add (md_add (rfl : c i % n = _) K1.symm) rfl]
          have a2 : c i + m * (t * c i + lin w (fun l => (y0' l).val) i) + lin w (fun l => (u' l).val) i
              = m * lin w (fun l => (y0' l).val) i + lin w (fun l => (u' l).val) i + n * c i := by
            rw [hn]; grind
          rw [a2, Nat.add_mul_mod_self_left])
        exact absurd (congrArg Fin.val this.1) (by simp)
      obtain ⟨l0, hl0⟩ := far
      have dl0 : d ≤ ((y0 l0).val - (y0' l0).val) + ((y0' l0).val - (y0 l0).val) := by
        apply Nat.le_of_mul_le_mul_left (c := m) _ (by omega)
        rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub, hd]; exact hl0
      have d1 : 0 < d := by
        apply Nat.pos_of_ne_zero; intro h; rw [h, Nat.mul_zero] at hd; omega
      have dt : d < t := by have := Nat.mul_le_mul_right d hm; omega
      let lo := fun l => (y0 l).val - (y0' l).val
      have bnd (x) (hx : inS x) (l) : lo l ≤ (x.2 l).val ∧
          (x.2 l).val - lo l + (((y0 l).val - (y0' l).val) + ((y0' l).val - (y0 l).val)) < t := by
        obtain ⟨y', h⟩ := hx
        have := same x y' h l; have := (y' l).isLt; have := (x.2 l).isLt; simp only [lo]; omega
      let g := fun (x : Fin n × V (k+1) t) =>
        (x.1, ((⟨((x.2 l0).val - lo l0) % (t-d), Nat.mod_lt _ (by omega)⟩ : Fin (t-d)),
          (fun l => ⟨((x.2 (skip l0 l)).val - lo (skip l0 l)) % (t-1), Nat.mod_lt _ (by omega)⟩ : V k (t-1))))
      have := (pairs n (pairs (t-d) (box (t-1) k))).listBound
        (P.xs.filter fun x => @decide (inS x) (Classical.propDecidable _)) (P.nd.filter _) g (by
          intro x hx y hy h
          have ix : inS x := by simpa using (List.mem_filter.mp hx).2
          have iy : inS y := by simpa using (List.mem_filter.mp hy).2
          have e1 : x.1 = y.1 := by have := congrArg Prod.fst h; exact this
          refine Prod.ext e1 (funext fun l => Fin.ext ?_)
          rcases skip_cover l0 l with el | ⟨l', el⟩
          · rw [el]
            have e2 := congrArg (fun p => p.2.1.val) h
            simp only [g] at e2
            have bx := bnd x ix l0; have byy := bnd y iy l0
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
            omega
          · rw [← el]
            have e3 := congrArg (fun p => (p.2.2 l').val) h
            simp only [g] at e3
            have bx := bnd x ix (skip l0 l'); have byy := bnd y iy (skip l0 l')
            have n1 := nz (skip l0 l')
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e3
            omega)
      exact this
    · rw [cnt_zero P.xs inS (fun x _ hx => hS ⟨x, hx⟩)]; exact Nat.zero_le _
  exact A3 (by omega)

/-! ## Step 5 and the cliff -/

theorem cubeDip (hm : 2 ≤ m) : Sharp (m^(r+3)+1) (m^(r+2)) (axes (r+2)) := by
  have hX : m^(r+3) = m * m^(r+2) := Nat.pow_succ'
  have ht : 2 ≤ m^(r+2) := Nat.one_lt_pow (by omega) (by omega)
  refine ⟨basis (by rw [hX]; have := Nat.mul_le_mul_right (m^(r+2)) hm; omega), fun s F => ?_⟩
  apply noFree (k := r+1) (d := m^(r+1)) hm ht (by rw [hX]) Nat.pow_succ'.symm s F
  all_goals
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    try simp only [Nat.add_sub_cancel]
    generalize hXX : (p+1)^(r+3) = X at hX
    have tp : ((p+1)^(r+2))^(r+1+1) = (p+1) * X^(r+1) := by
      rw [← hXX, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_succ']; congr 1; grind
    have np : (X+1)^(r+1+1) = (X+1) * (X+1)^(r+1) := Nat.pow_succ'
    have Xm : p + 1 + 1 ≤ X := by
      have := Nat.mul_le_mul_left (p+1) ht; omega
    -- the side conditions of `C1` and `C2`
    have c2 : 2*r+1 < X := by
      have u := Nat.pow_le_pow_left hm (r+3)
      have v : r < 2^r := Nat.lt_two_pow_self
      have w : 2^(r+3) = 8 * 2^r := by rw [Nat.pow_add]; omega
      omega
    have c1 : (p+1)*(r*(p+2)) < X - (p+1) := by
      have h1 : r + 1 ≤ (p+1)^r := Nat.lt_pow_self (by omega)
      have h2 := Nat.mul_le_mul_right ((p+1)*(p+1)) h1
      have h3 : 2*(p+1) ≤ (p+1)*(p+1) := Nat.mul_le_mul_right _ (by omega)
      have h4 := Nat.mul_le_mul_left (r+1) h3
      have e1 : (r+1)*(2*(p+1)) = 2*(r*p) + 2*r + 2*p + 2 := by grind
      have e2 : r*(p+2) = r*p + 2*r := by grind
      have h5 : r*(p+2) + 1 < (p+1)^r * ((p+1)*(p+1)) := by omega
      have h6 := Nat.mul_lt_mul_of_pos_left h5 (show 0 < p+1 by omega)
      have e3 : X = (p+1) * ((p+1)^r * ((p+1)*(p+1))) := by rw [← hXX]; grind
      rw [Nat.mul_add, Nat.mul_one] at h6
      omega
    have C2' := C2 X r c2
    have C1' := C1 p (X - (p+1)) r c1
    rw [show X - (p+1) + (p+1) = X by omega] at C1'
  · -- A1
    intro h
    rw [tp, np] at h
    have e1 : (X+1) * (2 * ((p+1) * X^(r+1))) = ((X+1)*(p+1)) * (2 * X^(r+1)) := by grind
    have e2 : (p+1) * ((X+1) * (X+1)^(r+1)) = ((X+1)*(p+1)) * (X+1)^(r+1) := by grind
    rw [e1, e2] at h
    have := Nat.le_of_mul_le_mul_left h (Nat.mul_pos (by omega) (by omega))
    omega
  · -- A2
    intro h
    rw [tp, np] at h
    have e2 : p * ((X+1) * (X+1)^(r+1)) = (X+1) * (p * (X+1)^(r+1)) := by grind
    rw [e2] at h
    have := Nat.le_of_mul_le_mul_left h (by omega)
    omega
  · -- A3
    intro h
    rw [tp, np] at h
    have d1 : (p+1)^(r+2) - (p+1)^(r+1) = p * (p+1)^(r+1) := by
      rw [Nat.pow_succ (p+1) (r+1), Nat.mul_add, Nat.mul_one, Nat.mul_comm]; omega
    have d2 : (p+1)^(r+1) * ((p+1)^(r+2) - 1)^(r+1) = (X - (p+1))^(r+1) := by
      rw [← Nat.mul_pow, Nat.mul_sub_one, ← Nat.pow_succ', hXX]
    rw [d1] at h
    have e1 : p * ((X+1) * ((p+1) * X^(r+1))) = ((X+1)*p) * ((p+1) * X^(r+1)) := by grind
    have e2 : p * p * ((X+1) * (X+1)^(r+1)) + (X+1) * (p * (p+1)^(r+1) * ((p+1)^(r+2) - 1)^(r+1))
        = ((X+1)*p) * (p * (X+1)^(r+1) + (p+1)^(r+1) * ((p+1)^(r+2) - 1)^(r+1)) := by grind
    rw [e1, e2, d2] at h
    have pp : 0 < p := by omega
    have := Nat.le_of_mul_le_mul_left h (Nat.mul_pos (by omega) pp)
    omega

theorem cubeDip2 (hm : 2 ≤ m) : Sharp (m^3+1) (m^2) (axes 2) := cubeDip (r := 0) hm

/-! ## The left neighbour in rank two -/

def leftTower (m : Nat) : Cols 3 2 := cons (fun i => (m*m*m-1) - m^(i.val+1)) (axes 2)

theorem leftCore (hm : 2 ≤ m) {a x1 y1 x2 y2 : Nat} (ha : 1 ≤ a) (ha2 : a + 2 ≤ m*m)
    (hx1 : x1 + 2 ≤ m*m) (hy1 : y1 + 2 ≤ m*m) (hx2 : x2 + 2 ≤ m*m) (hy2 : y2 + 2 ≤ m*m)
    (E1 : x1 % (m*m*m-1) = (y1 + a*m) % (m*m*m-1))
    (E2 : x2 % (m*m*m-1) = (y2 + a*(m*m)) % (m*m*m-1)) : False := by
  have m3 : (m*m)*2 ≤ m*m*m := Nat.mul_le_mul_left (m*m) hm
  have m2 : 2*m ≤ m*m := Nat.mul_le_mul_right m hm
  generalize hn : m*m*m - 1 = n at E1 E2
  have am1 : a*m ≤ (m*m-2)*m := Nat.mul_le_mul_right m (by omega)
  have am2 : (m*m-2)*m = m*m*m - 2*m := by rw [Nat.sub_mul]
  have am0 : m ≤ a*m := Nat.le_mul_of_pos_left m ha
  rw [Nat.mod_eq_of_lt (by omega)] at E1 E2
  have ass : a*(m*m) = a*m*m := (Nat.mul_assoc a m m).symm
  rcases mod2 (show y1 + a*m < n + n by omega) with u|u
  · -- `a*m` is small, so `a < m`
    rw [u] at E1
    have a1 : a*m < m*m := by omega
    have a2 : a + 1 ≤ m := Nat.lt_of_mul_lt_mul_right a1
    have b1 : a*(m*m) ≤ (m-1)*(m*m) := Nat.mul_le_mul_right _ (by omega)
    have b2 : (m-1)*(m*m) = m*m*m - m*m := by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
    have b0 : m*m ≤ a*(m*m) := Nat.le_mul_of_pos_left _ ha
    rcases mod2 (show y2 + a*(m*m) < n + n by omega) with v|v <;> omega
  · -- `a*m` is large, so `a*m*m` wraps to a value just above `m*m`
    have c0 : (m*m - m)*m < a*m := by
      rw [Nat.sub_mul]; have : m*m*m - m*m < a*m := by omega
      exact this
    have c1 : m*m - m < a := Nat.lt_of_mul_lt_mul_right c0
    have c2 : (m*m - m + 1)*m ≤ a*m := Nat.mul_le_mul_right m (by omega)
    have c3 : (m*m - m + 1)*m = m*m*m - m*m + m := by
      rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul]
    obtain ⟨w, hw⟩ : ∃ w, a*m + w = n := ⟨n - a*m, by omega⟩
    have w1 : 2*m - 1 ≤ w := by omega
    have w2 : w + 1 ≤ m*m - m := by omega
    have d1 : w*m ≤ (m*m - m - 1)*m := Nat.mul_le_mul_right m (by omega)
    have d2 : (m*m - m - 1)*m = m*m*m - m*m - m := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
    have d3 : (2*m-1)*m ≤ w*m := Nat.mul_le_mul_right m w1
    have d4 : (2*m-1)*m = 2*(m*m) - m := by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
    have e1 : a*m*m + w*m = n*m := by rw [← Nat.add_mul, hw]
    have e2 : n*m = n + n*(m-1) := by
      rw [Nat.mul_sub_one]; have : n ≤ n*m := Nat.le_mul_of_pos_right n (by omega); omega
    have e3 : y2 + a*(m*m) = (y2 + (n - w*m)) + n*(m-1) := by omega
    rw [e3, Nat.add_mul_mod_self_left] at E2
    rcases mod2 (show y2 + (n - w*m) < n + n by omega) with v|v <;> omega

theorem leftFree (hm : 2 ≤ m) : Free (m*m*m-1) (m*m-1) (leftTower m) := by
  intro x y h
  have m3 : (m*m)*2 ≤ m*m*m := Nat.mul_le_mul_left (m*m) hm
  have m2 : 2*m ≤ m*m := Nat.mul_le_mul_right m hm
  have value (z : V 3 (m*m-1)) (i : Fin 2) :
      dot (leftTower m) z i = (z 0).val * ((m*m*m-1) - m^(i.val+1)) + (z i.succ).val := by
    rw [← pick (fun j => z j.succ) i]
    simp only [dot,leftTower,cons,Fin.foldr_succ,Fin.cases_zero,Fin.cases_succ]
  have pw (i : Fin 2) : m^(i.val+1) ≤ m*m := by
    have := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with e|e <;> rw [e] <;> simp [Nat.pow_succ]
    exact Nat.le_mul_of_pos_left m (by omega)
  -- each coordinate equation, with the long coordinate moved across
  have eq (i : Fin 2) : ((x i.succ).val + (y 0).val * m^(i.val+1)) % (m*m*m-1) =
      ((y i.succ).val + (x 0).val * m^(i.val+1)) % (m*m*m-1) := by
    have h1 := h i
    rw [value, value] at h1
    have h2 := md_add h1 (rfl : (((x 0).val + (y 0).val) * m^(i.val+1)) % (m*m*m-1) = _)
    have e1 : (x 0).val * ((m*m*m-1) - m^(i.val+1)) + (x i.succ).val + ((x 0).val + (y 0).val) * m^(i.val+1)
        = ((x i.succ).val + (y 0).val * m^(i.val+1)) + (m*m*m-1) * (x 0).val := by
      rw [Nat.mul_sub, Nat.add_mul]
      have := Nat.mul_le_mul_left (x 0).val (Nat.le_trans (pw i) (by omega : m*m ≤ m*m*m-1))
      rw [Nat.mul_comm (m*m*m-1)]; omega
    have e2 : (y 0).val * ((m*m*m-1) - m^(i.val+1)) + (y i.succ).val + ((x 0).val + (y 0).val) * m^(i.val+1)
        = ((y i.succ).val + (x 0).val * m^(i.val+1)) + (m*m*m-1) * (y 0).val := by
      rw [Nat.mul_sub, Nat.add_mul]
      have := Nat.mul_le_mul_left (y 0).val (Nat.le_trans (pw i) (by omega : m*m ≤ m*m*m-1))
      rw [Nat.mul_comm (m*m*m-1)]; omega
    rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h2
    exact h2
  have q0 : m^(0+1) = m := by simp
  have q1 : m^(1+1) = m*m := by simp [Nat.pow_succ]
  have E1 := eq 0; have E2 := eq 1
  simp only [Fin.val_zero, Fin.val_one, q0, q1] at E1 E2
  have b (z : V 3 (m*m-1)) (j) : (z j).val + 2 ≤ m*m := by have := (z j).isLt; omega
  -- reduce to `leftCore` with `a = |x 0 - y 0|`
  have main (u v : V 3 (m*m-1)) (le : (v 0).val ≤ (u 0).val)
      (E1 : ((u 1).val + (v 0).val * m) % (m*m*m-1) = ((v 1).val + (u 0).val * m) % (m*m*m-1))
      (E2 : ((u 2).val + (v 0).val * (m*m)) % (m*m*m-1) = ((v 2).val + (u 0).val * (m*m)) % (m*m*m-1)) :
      u = v := by
    obtain ⟨a, ha⟩ : ∃ a, (u 0).val = (v 0).val + a := ⟨(u 0).val - (v 0).val, by omega⟩
    have F1 : (u 1).val % (m*m*m-1) = ((v 1).val + a*m) % (m*m*m-1) := by
      apply cancelMod (c := (v 0).val * m)
      rw [Nat.add_comm _ (u 1).val, show (v 0).val * m + ((v 1).val + a*m) = (v 1).val + (u 0).val * m by
        rw [ha]; grind]
      exact E1
    have F2 : (u 2).val % (m*m*m-1) = ((v 2).val + a*(m*m)) % (m*m*m-1) := by
      apply cancelMod (c := (v 0).val * (m*m))
      rw [Nat.add_comm _ (u 2).val, show (v 0).val * (m*m) + ((v 2).val + a*(m*m)) = (v 2).val + (u 0).val * (m*m) by
        rw [ha]; grind]
      exact E2
    by_cases a0 : a = 0
    · subst a0
      simp only [Nat.zero_mul, Nat.add_zero] at F1 F2
      rw [Nat.mod_eq_of_lt (by have := b u 1; omega), Nat.mod_eq_of_lt (by have := b v 1; omega)] at F1
      rw [Nat.mod_eq_of_lt (by have := b u 2; omega), Nat.mod_eq_of_lt (by have := b v 2; omega)] at F2
      funext j
      match j with
      | 0 => exact Fin.ext (by omega)
      | 1 => exact Fin.ext F1
      | 2 => exact Fin.ext F2
    · exact (leftCore hm (a := a) (by omega) (by have := b u 0; omega) (b u 1) (b v 1) (b u 2) (b v 2)
        F1 F2).elim
  rcases Nat.le_total (y 0).val (x 0).val with le|le
  · exact main x y le E1 E2
  · exact (main y x le E1.symm E2.symm).symm

theorem leftNeighbour (hm : 2 ≤ m) :
    Free (m^3-1) (m^2-1) (leftTower m) ∧ ∀ w : Cols 3 2, ¬ Free (m^3-1) (m^2) w := by
  have e3 : m^3 = m*m*m := by simp [Nat.pow_succ]
  have e2 : m^2 = m*m := by simp [Nat.pow_succ]
  refine ⟨by rw [e3, e2]; exact leftFree hm, (cubeBelow (r := 1) hm ?_ ?_).2⟩
  · rw [e2, e3]; have : (m*m)*2 ≤ m*m*m := Nat.mul_le_mul_left (m*m) hm; omega
  · show m^3 - 1 < m^3; have : 0 < m^3 := Nat.pow_pos (by omega); omega

/-! ## The peak in the source's language -/

/-- In every rank `R = r+2 ≥ 2`, with `q = m^R`: `D_q` is `R+1`, `R+2`, `R+1` at the moduli
`m^(R+1) - 1`, `m^(R+1)`, `m^(R+1) + 1`. -/
theorem peakTriple (hm : 2 ≤ m) :
    Sharp (m^(r+3)-1) (m^(r+2)) (axes (r+2)) ∧
    Sharp (m^(r+3)) (m^(r+2)) (cubeTower m (r+1)) ∧
    Sharp (m^(r+3)+1) (m^(r+2)) (axes (r+2)) := by
  have hX : m^(r+3) = m * m^(r+2) := Nat.pow_succ'
  have ht : 2 ≤ m^(r+2) := Nat.one_lt_pow (by omega) (by omega)
  refine ⟨cubeBelow (r := r+1) hm ?_ ?_, cubePeak (r := r+1) hm, cubeDip hm⟩
  · show m^(r+2) ≤ m^(r+3)-1
    rw [hX]; have := Nat.mul_le_mul_right (m^(r+2)) hm; omega
  · show m^(r+3)-1 < m^(r+3)
    rw [hX]; have := Nat.mul_le_mul_right (m^(r+2)) hm; omega

#print axioms cubeFree
#print axioms cubePeak
#print axioms cubeBelow
#print axioms cubeDip2
#print axioms cubeDip
#print axioms peakTriple
#print axioms leftFree
#print axioms leftNeighbour
