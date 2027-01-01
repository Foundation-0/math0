import BilinearRankAndCoxeter.Coxeter

/-! # A finite torus proof of exceptional prime support -/

/-! ## Torus -/

/-! # The group algebra of a finite torus -/
namespace BilinearRankAndCoxeter.Coxeter.Torus
open Lean.Grind
attribute [local instance] Ring.intCast
abbrev V (n : Nat) := Fin n → Int
variable {n : Nat}
def zeroV (n : Nat) : V n := fun _ => 0
def plus (v w : V n) : V n := fun i => v i + w i
def neg (v : V n) : V n := fun i => -v i
def smul (c : Int) (v : V n) : V n := fun i => c * v i
def cong (q : Nat) (v w : V n) : Prop := ∀ i, (q : Int) ∣ v i - w i

structure Algebra (n q : Nat) (R : Type) [CommRing R] where
  X : V n → R
  unit : X (zeroV n) = 1
  add : ∀ v w, X (plus v w) = X v * X w
  period : ∀ v, X (smul q v) = 1
  ct : R → R
  ct_add : ∀ a b, ct (a + b) = ct a + ct b
  ct_zero : ct 0 = 0
  ct_hit : ∀ v, cong q v (zeroV n) → ct (X v) = 1
  ct_miss : ∀ v, ¬ cong q v (zeroV n) → ct (X v) = 0
  frob : ∀ a b : R, (a + b)^q = a^q + b^q

def parse (n : Nat) (a : List Nat) : V n := fun i => (a[i.val]?.getD 0 : Int)
def linear {R : Type} [CommRing R] (x : Fin n → R) (a : List Nat) : R :=
  ((List.finRange n).map fun i => Int.cast (parse n a i) * x i).sum
end BilinearRankAndCoxeter.Coxeter.Torus

namespace BilinearRankAndCoxeter.Coxeter.Torus
variable {n : Nat}
inductive Orbit (s : Fin n → V n → V n) (rho : V n) : V n → Prop where
  | start : Orbit s rho rho
  | step {x : V n} (i : Fin n) : Orbit s rho x → Orbit s rho (s i x)

def dot (v x : V n) := ((List.finRange n).map fun i => v i * x i).sum
def basis (i : Fin n) : V n := fun j => if j=i then 1 else 0
def refl (A : Fin n → V n) (i : Fin n) (x : V n) :=
  plus x (smul (-dot (A i) x) (basis i))
end BilinearRankAndCoxeter.Coxeter.Torus

namespace BilinearRankAndCoxeter.Coxeter.Torus
variable {n : Nat}
def ht (x : V n) := ((List.finRange n).map x).sum
def peak (P : List (V n)) := P.foldr plus (zeroV n)
end BilinearRankAndCoxeter.Coxeter.Torus


/-! ## Chain -/

/-! # Orbit counts without enumerating all Weyl group elements

A list of matrices represents left cosets for each step of the parabolic
chain. A simple reflection either exchanges two representatives, or
passes through as one generator from the preceding step. The checked
relations give a uniform multiset on every orbit, so the number of orbit
points divides the product of the lengths of the representative lists.
-/

namespace BilinearRankAndCoxeter.Coxeter.Torus.Chain
open Frame
variable {n m k : Nat}

theorem nodup_image {α β : Type} {l : List α} (h : l.Nodup) (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (h.imp (fun {a b} hab he => hab (hf a b he)))

theorem perm_fin {m : Nat} (t : Fin m → Fin m) (ht : ∀ j, t (t j) = j) :
    ((List.finRange m).map t).Perm (List.finRange m) := by
  apply (List.perm_ext_iff_of_nodup (nodup_image (List.nodup_finRange _) t
    (fun x y h => by have := congrArg t h; rwa [ht,ht] at this)) (List.nodup_finRange _)).mpr
  exact fun x => ⟨fun _ => List.mem_finRange _, fun _ =>
    List.mem_map.mpr ⟨t x,List.mem_finRange _,ht x⟩⟩

theorem perm_flat {α β : Type} (l : List α) {f g : α → List β}
    (h : ∀ a, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a t ih => exact List.Perm.append (h a) ih

theorem count_image {α : Type} [DecidableEq α] (s : α → α)
    (hs : ∀ a, s (s a) = a) (x : α) (w : List α) : (w.map s).count (s x) = w.count x := by
  have inj (x y) : s x = s y ↔ x = y := by
    exact ⟨fun h => by have := congrArg s h; rwa [hs,hs] at this, congrArg s⟩
  induction w with
  | nil => rfl
  | cons a t ih => simp [List.count_cons,inj,ih]

theorem total_count {α : Type} [DecidableEq α] {L : List α} (hn : L.Nodup)
    (w : List α) (hw : ∀ x ∈ w, x ∈ L) :
    (L.map fun x => w.count x).sum = w.length := by
  induction w with
  | nil => simp only [List.length_nil, List.count_nil]; induction L <;> simp_all
  | cons a w ih =>
    have h := ih (fun x hx => hw x (by simp [hx]))
    have ha : a ∈ L := hw a (by simp)
    have add (t : List α) : (t.map fun x => (a::w).count x).sum =
        (t.map fun x => w.count x).sum + t.count a := by
      induction t with
      | nil => rfl
      | cons x t ih' =>
        simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq] at *
        simp only [ih',show a = x ↔ x = a from eq_comm]
        omega
    rw [add,h,hn.count,ite_eq_left ha,List.length_cons]

theorem sum_const {α : Type} (l : List α) (b : Nat) :
    (l.map fun _ => b).sum = l.length * b := by
  induction l <;> simp_all [Nat.succ_mul, Nat.add_comm]

def Spread (s : Fin n → V n → V n) (rho : V n) (k b : Nat) : Prop :=
  ∃ w : List (V n), w.length = b ∧ (∀ x ∈ w, Orbit s rho x) ∧
    ∀ i : Fin n, i.val < k → (w.map (s i)).Perm w

theorem start (s : Fin n → V n → V n) (rho : V n) : Spread s rho 0 1 :=
  ⟨[rho],rfl,fun x hx => by rw [List.mem_singleton.mp hx]; exact .start,fun _ hi => by omega⟩

theorem size {b : Nat} {s : Fin n → V n → V n} {rho : V n}
    (hs : ∀ i x, s i (s i x) = x) (h : Spread s rho n b)
    {L : List (V n)} (hn : L.Nodup) (hl : ∀ x, x ∈ L ↔ Orbit s rho x) : L.length ∣ b := by
  classical
  obtain ⟨w,rfl,hw,hperm⟩ := h
  have same (x : V n) (hx : Orbit s rho x) : w.count x = w.count rho := by
    induction hx with
    | start => rfl
    | @step x i _ ih =>
      rw [← (hperm i i.isLt).count_eq (s i x), count_image _ (hs i), ih]
  refine ⟨w.count rho,?_⟩
  rw [← total_count hn w (fun x hx => (hl _).mpr (hw x hx)),
    List.map_congr_left (g := fun _ => w.count rho) (fun x hx => same x ((hl x).mp hx)),
    sum_const]

abbrev Mat (n : Nat) := Fin n → V n

abbrev Move (A : Mat n) (k : Nat) (M : Fin m → Mat n)
    (t : Fin n → Fin m → Fin m) (u : Fin n → Fin m → Fin n) (i : Fin n) (j : Fin m) : Prop :=
  if t i j = j then
    let b := u i j
    b.val < k ∧ ∀ d e : Fin n,
      refl A i (M j d) e = plus (M j d) (smul (-A b d) (M j b)) e
  else
    let l := t i j
    t i l = j ∧
      ∀ d e : Fin n, refl A i (M j d) e = M l d e

/-- The first matrix is the identity and every later one has a predecessor. -/
abbrev ChainStep (A : Mat n) (k : Nat) (M : Fin m → Mat n)
    (t : Fin n → Fin m → Fin m) (u : Fin n → Fin m → Fin n) : Prop :=
  (∀ j : Fin m, if j.val = 0 then ∀ d e : Fin n, M j d e = basis d e
    else ∃ i : Fin n, i.val < k+1 ∧ t i j < j) ∧
  (∀ i : Fin n, i.val < k+1 → ∀ j, Move A k M t u i j)

theorem dot_form (r x : V n) : dot r x =
    total (List.finRange n) (fun j => r j * x j) := by
  rw [dot,total,sumI,List.sum_eq_foldr]
  rfl

theorem dot_combine (r : V n) (M : Mat n) (x : V n) : dot r (combine M x) =
    total (List.finRange n) (fun j => x j * dot r (M j)) := by
  simp only [dot_form, combine, ← total_mul]
  rw [total_exchange]
  simp only [Int.mul_comm, Int.mul_left_comm]

theorem combine_refl (A M : Mat n) (i : Fin n) (x : V n) :
    combine M (refl A i x) = fun e =>
      total (List.finRange n) fun d => x d * plus (M d) (smul (-A i d) (M i)) e := by
  funext e
  have hn : total (List.finRange n) (fun j => basis i j * M j e) = M i e := by
    rw [total,sumI_single _ _ i (List.nodup_finRange _) (List.mem_finRange i)]
    · simp [basis]
    · intro j _ hj
      simp [basis,hj]
  simp only [combine, refl, plus, smul, Int.add_mul, total_add, Int.mul_add]
  rw [show (fun j => -dot (A i) x * basis i j * M j e) =
    (fun j => -dot (A i) x * (basis i j * M j e)) from
      funext (fun _ => Int.mul_assoc _ _ _),total_mul,hn,dot_form]
  rw [Int.neg_mul, ← total_mul_right]
  congr 1
  rw [← Int.neg_one_mul, ← total_mul]
  simp only [Int.mul_one,Int.mul_neg,Int.mul_comm,Int.mul_left_comm]

theorem refl_combine (A M : Mat n) (i : Fin n) (x : V n) :
    refl A i (combine M x) = fun e =>
      total (List.finRange n) fun d => x d * refl A i (M d) e := by
  funext e
  simp only [refl,plus,smul,dot_combine,Int.mul_add,total_add]
  rw [Int.neg_mul,← total_mul_right,← Int.neg_one_mul,← total_mul]
  unfold combine
  simp only [Int.neg_mul,Int.one_mul,Int.mul_neg,Int.mul_comm,Int.mul_left_comm]


variable {A : Mat n} {M : Fin m → Mat n}
    {t : Fin n → Fin m → Fin m} {u : Fin n → Fin m → Fin n}

theorem change_rep (h : ChainStep A k M t u) (i : Fin n) (hi : i.val < k+1)
    (j : Fin m) (hne : t i j ≠ j) (x : V n) :
    refl A i (combine (M j) x) = combine (M (t i j)) x := by
  have e := h.2 i hi j
  rw [Move,ite_eq_right hne] at e
  rw [refl_combine]
  funext b
  exact congrArg (total (List.finRange n)) (funext fun d => congrArg (x d * ·) (e.2 d b))

theorem fix_rep (h : ChainStep A k M t u) (i : Fin n) (hi : i.val < k+1)
    (j : Fin m) (he : t i j = j) (x : V n) :
    refl A i (combine (M j) x) = combine (M j) (refl A (u i j) x) := by
  have e := h.2 i hi j
  rw [Move,ite_eq_left he] at e
  rw [refl_combine,combine_refl]
  funext b
  exact congrArg (total (List.finRange n)) (funext fun d => congrArg (x d * ·) (e.2 d b))

theorem in_orbit (h : ChainStep A k M t u) (j : Fin m) {rho x : V n}
    (hx : Orbit (refl A) rho x) : Orbit (refl A) rho (combine (M j) x) := by
  have e := h.1 j
  split at e
  · have hM : M j = axis 1 := by
      funext d b
      rw [e]
      simp [basis,axis,eq_comm]
    rw [hM,show combine (axis 1) x = x from funext (sum_kronecker x)]
    exact hx
  · obtain ⟨i,hi,hlt⟩ := e
    have hne : t i j ≠ j := Fin.ne_of_lt hlt
    have hf := h.2 i hi j
    rw [Move,ite_eq_right hne] at hf
    have hf' : t i (t i j) ≠ t i j := by rw [hf.1]; exact Ne.symm hne
    have g := Orbit.step i (in_orbit h (t i j) hx)
    rw [change_rep h i hi _ hf',hf.1] at g
    exact g
termination_by j.val

theorem advance (h : ChainStep A k M t u) {rho : V n} {a : Nat}
    (p : Spread (refl A) rho k a) : Spread (refl A) rho (k+1) (m*a) := by
  obtain ⟨w,rfl,hw,hw'⟩ := p
  let W := fun j => w.map (combine (M j))
  refine ⟨(List.finRange m).flatMap W,?_,?_,?_⟩
  · simp only [W,List.length_flatMap,List.length_map,sum_const,List.length_finRange]
  · intro x hx
    obtain ⟨j,_,hy⟩ := List.mem_flatMap.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact in_orbit h j (hw v hv)
  · intro i hi
    have invol (j : Fin m) : t i (t i j) = j := by
      by_cases he : t i j = j
      · rw [he,he]
      have e := h.2 i hi j
      rw [Move,ite_eq_right he] at e
      exact e.1
    have eq := (perm_fin _ invol).flatMap_right W
    rw [List.flatMap_map] at eq
    rw [List.map_flatMap]
    refine List.Perm.trans (perm_flat _ fun j => ?_) eq
    by_cases he : t i j = j
    · have e := h.2 i hi j
      rw [Move,ite_eq_left he] at e
      have hh := (hw' (u i j) e.1).map (combine (M j))
      rw [List.map_map] at hh
      rw [he]
      simp only [W,List.map_map,Function.comp_def,fix_rep h i hi j he]
      exact hh
    · simp only [W,List.map_map,Function.comp_def,change_rep h i hi j he]
      exact .refl _

end BilinearRankAndCoxeter.Coxeter.Torus.Chain


/-! ## DenData -/

namespace BilinearRankAndCoxeter.Coxeter.Torus

variable {n : Nat}

structure DenData (A : Fin n → V n) (P : List (V n)) (rho : V n) (h : Nat) : Prop where
  top : peak P = rho
  pos : ∀ r ∈ P, 0 < ht r
  pair : ∀ i, dot (A i) rho = 2
  flip : ∀ i, ∃ L : List (V n), P.Perm (basis i :: L) ∧ (L.map (refl A i)).Perm L
  diag : ∀ i, A i i = 2
  bound : ∀ x, Orbit (refl A) rho x → ∀ i, (dot (A i) x).natAbs ≤ 2*(h-1)
  dominant : ∀ x, (∀ i, 2 ≤ dot (A i) x) → ht x ≤ ht rho → x = rho

end BilinearRankAndCoxeter.Coxeter.Torus


/-! ## Weyl -/

/-!
## Alternating support in the root lattice

Work first with integral coefficients on the infinite lattice. At the end
we reduce the exponents in the finite torus. The signed list below is an
expansion for reasoning by induction. It is never evaluated at a large rank.
-/
namespace BilinearRankAndCoxeter.Coxeter.Torus
namespace Weyl

variable {n : Nat} {A : Fin n → V n} {P : List (V n)} {rho : V n} {h q : Nat}

local instance vecEq : DecidableEq (V n) := fun x y =>
  if he : ∀ i, x i = y i then isTrue (funext he)
  else isFalse (fun hx => he (fun i => congrFun hx i))

abbrev Term (n : Nat) := V n × Int

def raw : List (V n) → List (Term n)
  | [] => [(zeroV n, 1)]
  | r :: rs =>
    (raw rs).map (fun t => (plus t.1 r, t.2)) ++
    (raw rs).map (fun t => (plus t.1 (neg r), -t.2))

def read (ts : List (Term n)) (x : V n) : Int :=
  (ts.map fun t => if t.1 = x then t.2 else 0).sum

def coeff (P : List (V n)) (x : V n) := read (raw P) x

theorem plus_eq (x r y : V n) : plus x r = y ↔ x = plus y (neg r) := by
  constructor
  · intro e
    funext i
    have := congrFun e i
    simp only [plus, neg] at this ⊢
    omega
  · intro e
    rw [e]
    funext i
    simp only [plus, neg]
    omega

theorem neg_twice (x : V n) : neg (neg x) = x := by
  funext i
  exact Int.neg_neg _

theorem read_shift (ts : List (Term n)) (r x : V n) :
    read (ts.map fun t => (plus t.1 r, t.2)) x = read ts (plus x (neg r)) := by
  simp only [read, List.map_map, Function.comp_def, plus_eq]

theorem read_neg_shift (ts : List (Term n)) (r x : V n) :
    read (ts.map fun t => (plus t.1 (neg r), -t.2)) x = -read ts (plus x r) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons]
    change (if plus t.1 (neg r) = x then -t.2 else 0) +
      read (ts.map fun t => (plus t.1 (neg r), -t.2)) x =
      -((if t.1 = plus x r then t.2 else 0) + read ts (plus x r))
    simp only [ih, plus_eq, neg_twice]
    split <;> omega

theorem coeff_cons (r : V n) (rs : List (V n)) (x : V n) :
    coeff (r :: rs) x = coeff rs (plus x (neg r)) - coeff rs (plus x r) := by
  rw [coeff, raw, read, List.map_append, List.sum_append]
  change read ((raw rs).map fun t => (plus t.1 r, t.2)) x +
    read ((raw rs).map fun t => (plus t.1 (neg r), -t.2)) x = _
  rw [read_shift, read_neg_shift, Int.sub_eq_add_neg]
  rfl

theorem coeff_nil (x : V n) : coeff [] x = if zeroV n = x then 1 else 0 := by
  simp [coeff, raw, read]

theorem plus_swap (x y z : V n) : plus (plus x y) z = plus (plus x z) y := by
  funext i
  exact Int.add_right_comm _ _ _

theorem coeff_perm {P Q : List (V n)} (hp : P.Perm Q) (x : V n) :
    coeff P x = coeff Q x := by
  induction hp generalizing x with
  | nil => rfl
  | cons r _ ih => rw [coeff_cons, coeff_cons, ih, ih]
  | trans _ _ h₁ h₂ => exact (h₁ x).trans (h₂ x)
  | swap r s t =>
    simp only [coeff_cons]
    rw [plus_swap x (neg s) (neg r), plus_swap x (neg s) r,
      plus_swap x s (neg r), plus_swap x s r]
    omega

theorem ht_plus (x y : V n) : ht (plus x y) = ht x + ht y := by
  simp only [ht, List.sum_eq_foldr]
  exact Frame.total_add (List.finRange n) x y

theorem ht_neg (x : V n) : ht (neg x) = -ht x := by
  unfold ht
  have f (l : List (Fin n)) : (l.map (neg x)).sum = -(l.map x).sum := by
    induction l with
    | nil => rfl
    | cons i t ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
        Int.neg_add]; rfl
  exact f _

theorem ht_smul_basis (i : Fin n) (a : Int) : ht (smul a (basis i)) = a := by
  rw [ht, List.sum_eq_foldr]
  change sumI ((List.finRange n).map (smul a (basis i))) = a
  rw [sumI_single _ _ i (List.nodup_finRange _) (List.mem_finRange i)]
  · simp [smul, basis]
  · intro j _ hne
    simp [smul, basis, hne]

theorem dt_plus (v x y : V n) : dot v (plus x y) = dot v x + dot v y := by
  simp only [dot, plus, Int.mul_add, List.sum_eq_foldr]
  exact Frame.total_add (List.finRange n) (fun i => v i * x i) (fun i => v i * y i)

theorem dt_neg (v x : V n) : dot v (neg x) = -dot v x := by
  change ht (fun i => v i * (-x i)) = -ht (fun i => v i * x i)
  simp only [Int.mul_neg]
  exact ht_neg _

theorem dt_smul_basis (v : V n) (i : Fin n) (a : Int) :
    dot v (smul a (basis i)) = v i * a := by
  rw [dot, List.sum_eq_foldr]
  change sumI ((List.finRange n).map fun j => v j * smul a (basis i) j) = _
  rw [sumI_single _ _ i (List.nodup_finRange _) (List.mem_finRange i)]
  · simp [smul, basis]
  · intro j _ hne
    simp [smul, basis, hne]

theorem dt_basis (v : V n) (i : Fin n) : dot v (basis i) = v i := by
  have h : smul 1 (basis i) = basis i := funext fun _ => Int.one_mul _
  have t := dt_smul_basis v i 1
  rwa [h, Int.mul_one] at t

theorem r_plus (i : Fin n) (x y : V n) :
    refl A i (plus x y) = plus (refl A i x) (refl A i y) := by
  rw [refl, dt_plus, refl, refl]
  funext j
  simp only [plus, smul, Int.neg_add, Int.add_mul]
  omega

theorem r_neg (i : Fin n) (x : V n) :
    refl A i (neg x) = neg (refl A i x) := by
  rw [refl, dt_neg, refl]
  funext j
  simp only [plus, smul, neg, Int.neg_mul]
  omega

theorem r_self (hd : ∀ i, A i i = 2) (i : Fin n) :
    refl A i (basis i) = neg (basis i) := by
  rw [refl, dt_basis, hd]
  funext j
  simp only [plus, smul, neg]
  omega

theorem r_twice (hd : ∀ i, A i i = 2) (i : Fin n) (x : V n) :
    refl A i (refl A i x) = x := by
  rw [refl, refl, dt_plus, dt_smul_basis, hd]
  have he : -(dot (A i) x + 2 * -dot (A i) x) = dot (A i) x := by omega
  rw [he]
  funext j
  simp only [plus, smul, Int.neg_mul]
  omega

theorem r_zero (i : Fin n) : refl A i (zeroV n) = zeroV n := by
  have e := r_neg (A := A) i (zeroV n)
  have z : neg (zeroV n) = zeroV n := rfl
  rw [z] at e
  funext j
  have h := congrFun e j
  change refl A i (zeroV n) j = -(refl A i (zeroV n) j) at h
  change _ = (0 : Int)
  omega

theorem coeff_reflect (hd : ∀ i, A i i = 2) (i : Fin n) (L : List (V n)) (x : V n) :
    coeff (L.map (refl A i)) (refl A i x) = coeff L x := by
  induction L generalizing x with
  | nil =>
    have iff0 : zeroV n = refl A i x ↔ zeroV n = x := by
      constructor
      · intro he
        have := congrArg (refl A i) he
        rwa [r_zero, r_twice hd] at this
      · intro he
        rw [← he, r_zero]
    simp only [List.map_nil, coeff_nil, iff0]
  | cons r t ih =>
    rw [List.map_cons, coeff_cons, coeff_cons, ← r_neg, ← r_plus, ← r_plus, ih, ih]

theorem anti (d : DenData A P rho h) (i : Fin n) (x : V n) :
    coeff P (refl A i x) = -coeff P x := by
  obtain ⟨L, hP, hL⟩ := d.flip i
  rw [coeff_perm hP, coeff_perm hP, coeff_cons, coeff_cons]
  rw [← r_self d.diag i, ← r_plus, ← coeff_perm hL, coeff_reflect d.diag]
  have ht : refl A i (neg (basis i)) = basis i := by
    rw [r_neg, r_self d.diag, neg_twice]
  have hh : coeff L (plus (refl A i x) (basis i)) = coeff L (plus x (neg (basis i))) := by
    rw [← coeff_perm hL, ← coeff_reflect d.diag i L (plus x (neg (basis i))), r_plus, ht]
  rw [hh]
  rw [r_self d.diag]
  omega


theorem peak_cons (r : V n) (rs : List (V n)) :
    peak (r :: rs) = plus r (peak rs) := rfl

theorem support_height (P : List (V n)) (pos : ∀ r ∈ P, 0 < ht r)
    (x : V n) (hx : coeff P x ≠ 0) :
    ht x ≤ ht (peak P) ∧ ∀ v, (2 : Int) ∣ dot v (peak P) - dot v x := by
  induction P generalizing x with
  | nil =>
    rw [coeff_nil] at hx
    split at hx
    · rename_i he
      subst x
      change ht (zeroV n) ≤ ht (zeroV n) ∧ ∀ v, (2 : Int) ∣ dot v (zeroV n) - dot v (zeroV n)
      simp
    · exact False.elim (hx rfl)
  | cons r rs ih =>
    have hr := pos r (by simp)
    have pos' : ∀ y ∈ rs, 0 < ht y := fun y hy => pos y (List.mem_cons.mpr (.inr hy))
    rw [coeff_cons] at hx
    rw [peak_cons, ht_plus]
    by_cases hl : coeff rs (plus x (neg r)) = 0
    · have hn : coeff rs (plus x r) ≠ 0 := by omega
      obtain ⟨hb,he⟩ := ih pos' _ hn
      rw [ht_plus] at hb
      refine ⟨by omega, ?_⟩
      intro v
      specialize he v
      rw [dt_plus] at he ⊢
      omega
    · obtain ⟨hb,he⟩ := ih pos' _ hl
      rw [ht_plus, ht_neg] at hb
      refine ⟨by omega, ?_⟩
      intro v
      specialize he v
      rw [dt_plus, dt_neg] at he
      rw [dt_plus]
      omega

theorem peak_one (P : List (V n)) (pos : ∀ r ∈ P, 0 < ht r) :
    coeff P (peak P) = 1 := by
  induction P with
  | nil => rw [coeff_nil]; simp [peak]
  | cons r rs ih =>
    have hr := pos r (by simp)
    have pos' : ∀ y ∈ rs, 0 < ht y := fun y hy => pos y (List.mem_cons.mpr (.inr hy))
    have hbad : coeff rs (plus (peak (r::rs)) r) = 0 := by
      apply Classical.byContradiction
      intro hh
      have he := (support_height rs pos' _ hh).1
      rw [peak_cons, ht_plus, ht_plus] at he
      omega
    have heq : plus (peak (r::rs)) (neg r) = peak rs := by
      funext i
      simp only [peak_cons, plus, neg]
      omega
    rw [coeff_cons, heq, ih pos', hbad, Int.sub_zero]

theorem top_one (d : DenData A P rho h) : coeff P rho = 1 := by
  have he := peak_one _ d.pos
  rwa [d.top] at he

theorem orbit_unit (d : DenData A P rho h) {x : V n} (hx : Orbit (refl A) rho x) :
    coeff P x = 1 ∨ coeff P x = -1 := by
  induction hx with
  | start => exact Or.inl (top_one d)
  | step i _ ih => rw [anti d]; omega

theorem support_raise (d : DenData A P rho h) {x : V n} (hx : coeff P x ≠ 0)
    (hne : x ≠ rho) : ∃ i, ht x < ht (refl A i x) := by
  obtain ⟨hb, he⟩ := support_height P d.pos x hx
  rw [d.top] at hb he
  apply Classical.byContradiction
  intro hn
  apply hne
  apply d.dominant _ _ hb
  intro i
  have hp : ¬ ht x < ht (refl A i x) := fun hi => hn ⟨i, hi⟩
  rw [refl, ht_plus, ht_smul_basis] at hp
  have nz : dot (A i) x ≠ 0 := by
    intro hz
    have hf : refl A i x = x := by
      rw [refl, hz]
      funext j
      simp [plus, smul]
    have ha := anti d i x
    rw [hf] at ha
    omega
  specialize he (A i)
  rw [d.pair i] at he
  omega

theorem denominator_support (d : DenData A P rho h) (x : V n) :
    coeff P x ≠ 0 ↔ Orbit (refl A) rho x := by
  constructor
  · intro hx
    by_cases he : x = rho
    · rw [he]
      exact .start
    · obtain ⟨i, hi⟩ := support_raise d hx he
      have hy : coeff P (refl A i x) ≠ 0 := by rw [anti d]; omega
      have ho := (denominator_support d (refl A i x)).mp hy
      have ht := Orbit.step i ho
      rwa [r_twice d.diag] at ht
  · intro hx
    have := orbit_unit d hx
    omega
termination_by (ht rho - ht x).toNat
decreasing_by
  have hb := (support_height _ d.pos _ hy).1
  rw [d.top] at hb
  omega

theorem dt_cong {x y : V n} (hc : cong q x y) (v : V n) :
    (q : Int) ∣ dot v x - dot v y := by
  have hm := Frame.total_dvd (List.finRange n) (q : Int)
    (fun i => v i * x i - v i * y i) (by
      intro i _
      rw [← Int.mul_sub]
      exact Int.dvd_mul_of_dvd_right (hc i))
  have hs (l : List (Fin n)) : Frame.total l (fun i => v i * x i - v i * y i) =
      Frame.total l (fun i => v i * x i) - Frame.total l (fun i => v i * y i) := by
    induction l with
    | nil => rfl
    | cons i is ih =>
      change (v i * x i - v i * y i) + Frame.total is (fun i => v i * x i - v i * y i) =
        (v i * x i + Frame.total is (fun i => v i * x i)) -
        (v i * y i + Frame.total is (fun i => v i * y i))
      rw [ih]
      omega
  rw [hs] at hm
  simp only [dot, List.sum_eq_foldr]
  exact hm

theorem r_cong {x y : V n} (hc : cong q x y) (i : Fin n) :
    cong q (refl A i x) (refl A i y) := by
  intro j
  have hd := Int.dvd_mul_of_dvd_left (c := basis i j) (dt_cong hc (A i))
  have he := Int.dvd_sub (hc j) hd
  rw [Int.sub_mul] at he
  simp only [refl, plus, smul, Int.neg_mul]
  rw [show x j + -(dot (A i) x * basis i j) - (y j + -(dot (A i) y * basis i j)) =
      x j - y j - (dot (A i) x * basis i j - dot (A i) y * basis i j) by omega]
  exact he

theorem small_difference (hp : Prime q) (ho : ¬ q ∣ 2) (hq : h < q)
    {z : Int} (hz : z.natAbs ≤ 2*(h-1)) (he : (2 : Int) ∣ 2-z)
    (hd : (q : Int) ∣ 2-z) : z = 2 := by
  obtain ⟨t, ht⟩ := he
  have htp := hp.1
  have hq' : q ∣ 2 * t.natAbs := by
    rw [ht] at hd
    have := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this
  have htd := (hp.2 _ _ hq').resolve_left ho
  by_cases hzero : t.natAbs = 0
  · omega
  · have := Nat.le_of_dvd (by omega) htd
    omega

theorem orbit_inj (d : DenData A P rho h) (hq : h < q) (ho : ¬ q ∣ 2) (hp : Prime q)
    {x y : V n} (hx : Orbit (refl A) rho x) (hy : Orbit (refl A) rho y)
    (hc : cong q x y) : x = y := by
  induction hx generalizing y with
  | start =>
    have hn := (denominator_support d y).mpr hy
    obtain ⟨hb, he⟩ := support_height _ d.pos y hn
    rw [d.top] at hb he
    symm
    apply d.dominant y _ hb
    intro i
    have ht := dt_cong hc (A i)
    specialize he (A i)
    rw [d.pair] at ht he
    exact Int.le_of_eq (small_difference hp ho hq (d.bound y hy i) he ht).symm
  | @step x i _ ih =>
    have h' := r_cong (A := A) hc i
    rw [r_twice d.diag] at h'
    have he := ih (Orbit.step i hy) h'
    rw [he, r_twice d.diag]


/-- A duplicate-free list of all candidate exponent vectors. -/
theorem keys (l : List (V n)) : ∃ k : List (V n), k.Nodup ∧ ∀ x, x ∈ k ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨k, hk, he⟩ := ih
    by_cases hm : a ∈ k
    · refine ⟨k, hk, fun x => ?_⟩
      rw [List.mem_cons, ← he]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hm) id⟩
    · exact ⟨a :: k, List.nodup_cons.mpr ⟨hm, hk⟩, fun x => by simp only [List.mem_cons, he]⟩

theorem key_present {ts : List (Term n)} {x : V n} (hx : read ts x ≠ 0) :
    x ∈ ts.map Prod.fst := by
  apply Classical.byContradiction
  intro h
  apply hx
  rw [read, List.sum_eq_foldr]
  apply sumI_zero
  intro t ht
  exact ite_eq_right (fun he => h (List.mem_map.mpr ⟨t, ht, he⟩))

open Lean.Grind Semiring Ring CommSemiring
open AddCommMonoid (zero_add add_left_comm)
open AddCommGroup (neg_add neg_zero neg_neg add_neg_cancel)

attribute [local instance] Ring.intCast Semiring.natCast
variable {R : Type} [CommRing R]

def den (X : V n → R) (P : List (V n)) : R :=
  (P.map fun r => X r - X (neg r)).prod

def integral (X : V n → R) (ts : List (Term n)) : R :=
  (ts.map fun t => Int.cast t.2 * X t.1).sum

theorem append_sum (a b : List R) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp [zero_add]
  | cons x a ih => simp only [List.cons_append, List.sum_cons, ih, add_assoc]

theorem shift_integral (X : V n → R) (hx : ∀ v w, X (plus v w) = X v * X w)
    (r : V n) (ts : List (Term n)) :
    integral X (ts.map fun t => (plus t.1 r, t.2)) = X r * integral X ts := by
  induction ts with
  | nil => simp [integral, mul_zero]
  | cons t ts ih =>
    rw [List.map_cons]
    change Int.cast t.2 * X (plus t.1 r) +
      integral X (ts.map fun t => (plus t.1 r, t.2)) =
      X r * (Int.cast t.2 * X t.1 + integral X ts)
    rw [ih, hx, left_distrib]
    simp only [mul_assoc, mul_comm]

theorem shift_neg_integral (X : V n → R) (hx : ∀ v w, X (plus v w) = X v * X w)
    (r : V n) (ts : List (Term n)) :
    integral X (ts.map fun t => (plus t.1 (neg r), -t.2)) =
      -(X (neg r) * integral X ts) := by
  induction ts with
  | nil => simp [integral, mul_zero, neg_zero]
  | cons t ts ih =>
    rw [List.map_cons]
    change Int.cast (-t.2) * X (plus t.1 (neg r)) +
      integral X (ts.map fun t => (plus t.1 (neg r), -t.2)) =
      -(X (neg r) * (Int.cast t.2 * X t.1 + integral X ts))
    rw [ih, hx, left_distrib, intCast_neg, neg_mul, neg_add]
    simp only [mul_assoc, mul_left_comm, mul_comm]

theorem signed_expansion (X : V n → R) (hu : X (zeroV n) = 1)
    (hx : ∀ v w, X (plus v w) = X v * X w) (P : List (V n)) :
    integral X (raw P) = den X P := by
  induction P with
  | nil => simp [integral, raw, den, hu, intCast_one, one_mul, add_zero]
  | cons r rs ih =>
    rw [raw, integral, List.map_append, append_sum]
    change integral X ((raw rs).map fun t => (plus t.1 r, t.2)) +
      integral X ((raw rs).map fun t => (plus t.1 (neg r), -t.2)) =
      (X r - X (neg r)) * den X rs
    rw [shift_integral X hx, shift_neg_integral X hx, ih, sub_eq_add_neg, right_distrib,
      neg_mul]

theorem sum_zero {α : Type} (l : List α) (f : α → R)
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), zero_add]
    exact ih (fun b hb => h b (List.mem_cons.mpr (.inr hb)))

theorem sum_add {α : Type} (l : List α) (f g : α → R) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [add_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_assoc]
    rw [add_left_comm (g a)]

theorem sum_one {α : Type} (l : List α) (f : α → R) (x : α)
    (hn : l.Nodup) (hx : x ∈ l) (hf : ∀ y ∈ l, y ≠ x → f y = 0) :
    (l.map f).sum = f x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    obtain ⟨hy, hn'⟩ := List.nodup_cons.mp hn
    cases List.mem_cons.mp hx with
    | inl he =>
      subst x
      have hz : ∀ z ∈ ys, f z = 0 := fun z hz =>
        hf z (List.mem_cons.mpr (.inr hz)) (fun he => hy (he ▸ hz))
      rw [sum_zero ys f hz, add_zero]
    | inr ht =>
      have hne : y ≠ x := fun he => hy (he.symm ▸ ht)
      rw [hf y (by simp) hne, zero_add]
      exact ih hn' ht (fun z hz => hf z (List.mem_cons.mpr (.inr hz)))

theorem group_terms (X : V n → R) (ts : List (Term n)) (k : List (V n))
    (hn : k.Nodup) (hk : ∀ t ∈ ts, t.1 ∈ k) :
    integral X ts = (k.map fun x => Int.cast (read ts x) * X x).sum := by
  induction ts with
  | nil =>
    change 0 = _
    symm
    apply sum_zero
    intro x _
    change Int.cast 0 * X x = 0
    rw [intCast_zero, zero_mul]
  | cons t ts ih =>
    have he (x : V n) : (Int.cast (read (t :: ts) x) : R) =
        Int.cast (if t.1 = x then t.2 else 0) + Int.cast (read ts x) := intCast_add _ _
    change Int.cast t.2 * X t.1 + integral X ts = _
    simp only [he, right_distrib, sum_add]
    rw [sum_one _ _ _ hn (hk t (by simp)), ite_eq_left rfl,
      ih (fun u hu => hk u (List.mem_cons.mpr (.inr hu)))]
    intro y _ hne
    rw [ite_eq_right (Ne.symm hne), intCast_zero, zero_mul]

def trim (P : List (V n)) (k : List (V n)) := k.filter fun x => decide (coeff P x ≠ 0)

theorem trim_expansion (X : V n → R) (P : List (V n)) (k : List (V n)) :
    (k.map fun x => Int.cast (coeff P x) * X x).sum =
      ((trim P k).map fun x => Int.cast (coeff P x) * X x).sum := by
  induction k with
  | nil => rfl
  | cons x xs ih =>
    by_cases hz : coeff P x = 0
    · simp only [trim] at ih ⊢
      simp [hz, intCast_zero, zero_mul, zero_add, ih]
    · simp only [trim] at ih ⊢
      simp [hz, ih]

theorem denominator_identity (d : DenData A P rho h) (k : List (V n))
    (hn : k.Nodup) (hk : ∀ x, x ∈ k ↔ x ∈ (raw P).map Prod.fst) :
    (trim P k).Nodup ∧ (∀ x, x ∈ trim P k ↔ Orbit (refl A) rho x) ∧
    ∀ X : V n → R, X (zeroV n) = 1 → (∀ v w, X (plus v w) = X v * X w) →
      den X P = ((trim P k).map fun x => Int.cast (coeff P x) * X x).sum := by
  refine ⟨List.Pairwise.filter _ hn, ?_, ?_⟩
  · intro x
    rw [trim, List.mem_filter, decide_eq_true_eq, ← denominator_support d]
    exact ⟨fun hx => hx.2, fun hx => ⟨(hk _).mpr (key_present hx), hx⟩⟩
  · intro X hu ha
    rw [← trim_expansion, ← signed_expansion X hu ha P]
    exact group_terms X _ _ hn (fun t ht => (hk _).mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))


theorem den_neg (X : V n → R) (P : List (V n)) :
    den (fun v => X (neg v)) P = den X P ∨
    den (fun v => X (neg v)) P = -den X P := by
  induction P with
  | nil => exact .inl rfl
  | cons r rs ih =>
    have e : den (fun v => X (neg v)) (r :: rs) =
        (X (neg r) - X (neg (neg r))) * den (fun v => X (neg v)) rs := rfl
    have e' : den X (r :: rs) = (X r - X (neg r)) * den X rs := rfl
    rw [e, e', neg_twice, ← AddCommGroup.neg_sub, neg_mul]
    cases ih with
    | inl ht => exact Or.inr (by rw [ht])
    | inr ht => exact Or.inl (by rw [ht, mul_neg, neg_neg])

theorem ct_neg (B : Algebra n q R) (z : R) : B.ct (-z) = -B.ct z := by
  rw [← AddCommGroup.add_right_inj (B.ct z), ← B.ct_add, add_neg_cancel, B.ct_zero,
    add_neg_cancel]

theorem ct_pair (d : DenData A P rho h) (hq : h < q) (ho : ¬ q ∣ 2) (hp : Prime q)
    (B : Algebra n q R) (x y : V n)
    (hx : Orbit (refl A) rho x) (hy : Orbit (refl A) rho y) :
    B.ct (Int.cast (coeff P x) * B.X x * (Int.cast (coeff P y) * B.X (neg y))) =
    if x = y then 1 else 0 := by
  by_cases he : x = y
  · subst y
    have hc : cong q (plus x (neg x)) (zeroV n) := by
      intro i
      simp [plus, neg, zeroV, Int.add_neg_eq_sub]
    cases orbit_unit d hx with
    | inl hw =>
      rw [hw, intCast_one, one_mul, one_mul, ← B.add, B.ct_hit _ hc, ite_eq_left rfl]
    | inr hw =>
      rw [hw, intCast_neg, intCast_one, neg_mul, one_mul, neg_mul (1 : R) (B.X (neg x)), one_mul, neg_mul,
        mul_neg, neg_neg, ← B.add, B.ct_hit _ hc, ite_eq_left rfl]
  · have hc : ¬ cong q (plus x (neg y)) (zeroV n) := by
      intro hz
      apply he
      apply orbit_inj d hq ho hp hx hy
      intro i
      simpa only [plus, neg, zeroV, Int.sub_zero, Int.add_neg_eq_sub] using hz i
    rw [ite_eq_right he]
    rcases orbit_unit d hx with hw | hw <;> rcases orbit_unit d hy with hv | hv <;>
      simp only [hw, hv, intCast_neg, intCast_one, neg_mul, one_mul, mul_neg, neg_neg,
        ← B.add, ct_neg B, B.ct_miss _ hc, neg_zero]

theorem ct_linear (B : Algebra n q R) (u : R) (f : V n → R) (l : List (V n)) :
    B.ct (u * (l.map f).sum) = (l.map (fun x => B.ct (u * f x))).sum := by
  induction l with
  | nil => simp [mul_zero, B.ct_zero]
  | cons x xs ih => rw [List.map_cons, List.sum_cons, left_distrib, B.ct_add, ih,
      List.map_cons, List.sum_cons]

theorem ct_row (d : DenData A P rho h) (hq : h < q) (ho : ¬ q ∣ 2) (hp : Prime q)
    (B : Algebra n q R) (l : List (V n)) (hn : l.Nodup)
    (hl : ∀ x, x ∈ l ↔ Orbit (refl A) rho x)
    (x : V n) (hx : x ∈ l) :
    B.ct (Int.cast (coeff P x) * B.X x *
      (l.map (fun y => Int.cast (coeff P y) * B.X (neg y))).sum) = 1 := by
  rw [ct_linear, sum_one _ _ x hn hx]
  · rw [ct_pair d hq ho hp B x x ((hl x).mp hx) ((hl x).mp hx), ite_eq_left rfl]
  · intro y hy hne
    rw [ct_pair d hq ho hp B x y ((hl x).mp hx) ((hl y).mp hy), ite_eq_right (Ne.symm hne)]

theorem ct_count (B : Algebra n q R) (l : List (V n)) (f : V n → R) (u : R)
    (hc : ∀ x ∈ l, B.ct (f x * u) = 1) :
    B.ct ((l.map f).sum * u) = Nat.cast l.length := by
  induction l with
  | nil => simp [zero_mul, B.ct_zero, natCast_zero]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, right_distrib, B.ct_add, hc x (by simp),
      ih (fun y hy => hc y (List.mem_cons.mpr (.inr hy))),
      List.length_cons, natCast_succ, add_comm]

end Weyl

open Lean.Grind Semiring Ring CommSemiring Weyl
attribute [local instance] Ring.intCast Semiring.natCast
variable {n q h : Nat} {A : Fin n → V n} {P : List (V n)} {rho : V n}
variable {R : Type} [CommRing R]

/-- The torus constant term of the denominator times its opposite is
    the orbit size. The orbit indices are supplied without multiplicity. -/
theorem denominator_constant (d : DenData A P rho h)
    (hq : h < q) (ho : ¬ q ∣ 2) (hp : Prime q) (B : Algebra n q R) :
    ∃ l : List (V n), l.Nodup ∧ (∀ x, x ∈ l ↔ Orbit (refl A) rho x) ∧
      B.ct (den B.X P * den (fun v => B.X (neg v)) P) = Nat.cast l.length := by
  obtain ⟨k, hn, hk⟩ := keys ((raw P).map Prod.fst)
  obtain ⟨hn', hl, he⟩ := denominator_identity (R := R) d k hn hk
  refine ⟨trim P k, hn', hl, ?_⟩
  have hneg (v w : V n) : B.X (neg (plus v w)) = B.X (neg v) * B.X (neg w) := by
    have e : neg (plus v w) = plus (neg v) (neg w) := funext fun _ => Int.neg_add
    rw [e, B.add]
  rw [he B.X B.unit B.add, he (fun v => B.X (neg v)) B.unit hneg]
  exact ct_count B _ _ _ (ct_row d hq ho hp B _ hn' hl)

/-- Nonvanishing at every prime beyond the ordinary Coxeter cutoff. -/
theorem denominator_nonzero [IsCharP R q] (d : DenData A P rho h)
    (hq : h < q) (ho : ¬ q ∣ 2) (hp : Prime q)
    (hc : ∀ L : List (V n), L.Nodup → (∀ x, x ∈ L ↔ Orbit (refl A) rho x) → ¬ q ∣ L.length)
    (B : Algebra n q R) : ((P.map fun r => B.X r - B.X (neg r)).prod)^2 ≠ 0 := by
  intro hz
  change den B.X P ^ 2 = 0 at hz
  rw [pow_two] at hz
  obtain ⟨l, hn, hl, he⟩ := denominator_constant d hq ho hp B
  have z : den B.X P * den (fun v => B.X (neg v)) P = 0 := by
    cases den_neg B.X P with
    | inl h => rw [h, hz]
    | inr h => rw [h, mul_neg, hz, AddCommGroup.neg_zero]
  rw [z, B.ct_zero] at he
  exact hc l hn hl (Nat.dvd_iff_mod_eq_zero.mpr
    ((IsCharP.natCast_eq_zero_iff q l.length).mp he.symm))

end BilinearRankAndCoxeter.Coxeter.Torus


/-! ## Eval -/

/-! # Evaluation of the root product on q-nilpotent elements -/
namespace BilinearRankAndCoxeter.Coxeter.Torus

open Lean.Grind Semiring CommSemiring
open AddCommMonoid (zero_add add_left_comm)
open Packing
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] {n q : Nat}

/-- Evaluate a monomial with exponent vector a at the indicated coordinates. -/
def mon : List Nat → List R → R
  | a :: as, x :: xs => x ^ a * mon as xs
  | _, _ => 1

def form (r : List Nat) (xs : List R) := (List.zipWith (fun c y => Nat.cast c * y) r xs).sum

def value (xs : List R) (ts : List Term) : R :=
  (ts.map (fun t => Nat.cast t.2 * mon t.1 xs)).sum

theorem eval_sum_append (a b : List R) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp [zero_add]
  | cons x a ih => simp only [List.cons_append, List.sum_cons, ih, add_assoc]

theorem mon_trivial (n : Nat) (xs : List R) : mon (List.replicate n 0) xs = 1 := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs <;> simp [List.replicate_succ, mon, ih, pow_zero, one_mul]

theorem mon_add (a b : List Nat) (xs : List R) (he : a.length = b.length) :
    mon (List.zipWith (· + ·) a b) xs = mon a xs * mon b xs := by
  induction a generalizing b xs with
  | nil => cases b <;> cases xs <;> simp [mon, one_mul] at *
  | cons u a ih =>
    cases b with
    | nil => simp at he
    | cons v b =>
      cases xs with
      | nil => simp [mon, one_mul]
      | cons x xs =>
        rw [List.zipWith_cons_cons, mon, mon, mon, ih _ _ (by simpa using he), pow_add]
        simp only [mul_assoc, mul_left_comm]

theorem value_linear (r : List Nat) (xs : List R) (he : r.length = xs.length) :
    value xs (Packing.linear r) = form r xs := by
  induction r generalizing xs with
  | nil => simp [value, form, Packing.linear]
  | cons a r ih =>
    cases xs with
    | nil => simp at he
    | cons x xs =>
      have ht := ih xs (by simpa using he)
      simp only [Packing.linear, value, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        mon, pow_zero, pow_one, one_mul, mon_trivial, mul_one]
      change Nat.cast a * x + value xs (Packing.linear r) = _
      rw [ht]
      rfl

theorem value_mul (xs : List R) (t : Term) (us : List Term)
    (hl : ∀ u ∈ us, t.1.length = u.1.length) :
    value xs (us.map (mulTerm t)) = Nat.cast t.2 * mon t.1 xs * value xs us := by
  induction us with
  | nil => simp [value, mul_zero]
  | cons u us ih =>
    rw [List.map_cons]
    change Nat.cast (t.2 * u.2) * mon (List.zipWith (· + ·) t.1 u.1) xs +
      value xs (us.map (mulTerm t)) =
      Nat.cast t.2 * mon t.1 xs * (Nat.cast u.2 * mon u.1 xs + value xs us)
    rw [ih (fun v hv => hl v (List.mem_cons.mpr (.inr hv))),
      mon_add _ _ _ (hl u (by simp)), left_distrib]
    have e : (Nat.cast (t.2 * u.2) : R) = Nat.cast t.2 * Nat.cast u.2 := natCast_mul _ _
    rw [e]
    simp only [mul_assoc, mul_left_comm]

theorem value_convolve (xs : List R) (ts us : List Term)
    (hl : ∀ t ∈ ts, ∀ u ∈ us, t.1.length = u.1.length) :
    value xs (convolve ts us) = value xs ts * value xs us := by
  induction ts with
  | nil => simp [convolve, value, zero_mul]
  | cons t ts ih =>
    rw [convolve, List.flatMap_cons, value, List.map_append, eval_sum_append]
    change value xs (us.map (mulTerm t)) + value xs (convolve ts us) =
      (Nat.cast t.2 * mon t.1 xs + value xs ts) * value xs us
    rw [value_mul _ _ _ (hl t (by simp)),
      ih (fun v hv => hl v (List.mem_cons.mpr (.inr hv))), right_distrib]

theorem value_expand (rs : List (List Nat)) (xs : List R)
    (hx : xs.length = n) (hrs : ∀ r ∈ rs, r.length = n) :
    value xs (expand n rs) = (rs.map (fun r => form r xs)).prod := by
  induction rs with
  | nil => simp [value, expand, mon_trivial, natCast_one, add_zero, one_mul]
  | cons r rs ih =>
    have hr := hrs r (by simp)
    have htail : ∀ s ∈ rs, s.length = n :=
      fun s hs => hrs s (List.mem_cons.mpr (.inr hs))
    rw [expand, value_convolve, ih htail, value_linear _ _ (hr.trans hx.symm)]
    · rfl
    · intro t ht u hu
      exact (linear_shape r t ht).1.trans (hr.trans (expand_shape rs n htail u hu).1.symm)

theorem form_ofFn (r : List Nat) (x : Fin n → R) (he : r.length = n) :
    form r (List.ofFn x) = Torus.linear x r := by
  induction n generalizing r with
  | zero =>
    have h : r = [] := List.eq_nil_of_length_eq_zero he
    simp [h, form, Torus.linear]
  | succ n ih =>
    cases r with
    | nil => simp at he
    | cons c r =>
      have ht := ih r (fun i => x i.succ) (by simpa using he)
      rw [List.ofFn_succ, form, List.zipWith_cons_cons, List.sum_cons]
      change Nat.cast c * x 0 + form r _ = _
      rw [ht, Torus.linear, Torus.linear, List.finRange_succ, List.map_cons, List.map_map,
        List.sum_cons]
      simp only [parse, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
        Ring.intCast_natCast, Function.comp_def, Fin.val_succ, List.getElem?_cons_succ]

theorem support_list (as : List (List Nat)) :
    ∃ l : List (List Nat), l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ as := by
  induction as with
  | nil => exact ⟨[], by simp⟩
  | cons a as ih =>
    obtain ⟨l, hd, he⟩ := ih
    by_cases hm : a ∈ l
    · refine ⟨l, hd, fun b => ?_⟩
      rw [List.mem_cons, ← he]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ hm) id⟩
    · exact ⟨a :: l, List.nodup_cons.mpr ⟨hm, hd⟩, fun b => by simp only [List.mem_cons, he]⟩

theorem eval_sum_zero {α : Type} (l : List α) (f : α → R)
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), zero_add]
    exact ih (fun b hb => h b (List.mem_cons.mpr (.inr hb)))

theorem eval_sum_add {α : Type} (l : List α) (f g : α → R) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [add_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_assoc]
    rw [add_left_comm (g a)]

theorem eval_single (xs : List R) (l : List (List Nat)) (t : Term)
    (hd : l.Nodup) (hm : t.1 ∈ l) :
    (l.map (fun a => Nat.cast (if t.1 = a then t.2 else 0) * mon a xs)).sum =
      Nat.cast t.2 * mon t.1 xs := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with he | hr
    · subst a
      rw [ite_eq_left rfl, eval_sum_zero, add_zero]
      intro b hb
      have hne : t.1 ≠ b := fun h => hn (h.symm ▸ hb)
      rw [ite_eq_right hne, natCast_zero, zero_mul]
    · have hne : t.1 ≠ a := fun h => hn (h ▸ hr)
      rw [ite_eq_right hne, natCast_zero, zero_mul, zero_add, ih ht hr]

theorem regroup (xs : List R) (ts : List Term) (l : List (List Nat))
    (hd : l.Nodup) (hm : ∀ t ∈ ts, t.1 ∈ l) :
    value xs ts = (l.map (fun a => Nat.cast (coeff a ts) * mon a xs)).sum := by
  induction ts with
  | nil =>
    change 0 = _
    symm
    apply eval_sum_zero
    intro a _
    change Nat.cast 0 * mon a xs = 0
    rw [natCast_zero, zero_mul]
  | cons t ts ih =>
    have e (a : List Nat) : (Nat.cast (coeff a (t::ts)) : R) =
        Nat.cast (if t.1 = a then t.2 else 0) + Nat.cast (coeff a ts) := natCast_add _ _
    change Nat.cast t.2 * mon t.1 xs + value xs ts = _
    simp only [e, right_distrib, eval_sum_add]
    rw [eval_single xs l t hd (hm t (by simp)),
      ih (fun u hu => hm u (List.mem_cons.mpr (.inr hu)))]

theorem mon_vanish (xs : List R) (a : List Nat) (he : a.length = xs.length)
    (hx : ∀ x ∈ xs, x ^ q = 0) (ha : ∃ j ∈ a, q ≤ j) : mon a xs = 0 := by
  induction a generalizing xs with
  | nil => simp at ha
  | cons j a ih =>
    cases xs with
    | nil => simp at he
    | cons x xs =>
      obtain ⟨k,hk,hq⟩ := ha
      rw [mon]
      rcases List.mem_cons.mp hk with rfl | hm
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hq
        rw [hm, pow_add, hx x (by simp), zero_mul, zero_mul]
      · have hx' : ∀ x ∈ xs, x ^ q = 0 :=
          fun y hy => hx y (List.mem_cons.mpr (.inr hy))
        rw [ih _ (by simpa using he) hx' ⟨k, hm, hq⟩, mul_zero]

/-- The factorial-weighted coefficients are sufficient because every
monomial with any exponent at least q already vanishes. -/
theorem eval_zero (g : TypeId) {q : Nat} (hp : Prime q) (rs : List (List Nat))
    (hlen : rs.length = degree g) (hrs : ∀ r ∈ rs, r.length = g.n)
    (hd : q ∣ mixed g (fun a => (Packing.coeff a (Packing.expand g.n rs) : Int)))
    {R : Type} [CommRing R] [IsCharP R q] (x : Fin g.n → R) (hx : ∀ i, x i ^ q = 0) :
    (rs.map (Torus.linear x)).prod = 0 := by
  let ts := expand g.n rs
  have he := List.map_congr_left (l := rs) (fun r hr => form_ofFn r x (hrs r hr))
  obtain ⟨l, hnd, hl⟩ := support_list (ts.map Prod.fst)
  rw [← he, ← value_expand rs (List.ofFn x) List.length_ofFn hrs,
    regroup _ ts l hnd (fun t ht => (hl _).mpr (List.mem_map.mpr ⟨t,ht,rfl⟩))]
  apply eval_sum_zero
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ((hl a).mp ha)
  obtain ⟨htl, htw⟩ := expand_shape rs g.n hrs t ht
  have hdiv := (dvd_mixed_iff g _ q).mp hd t.1 ((mem_comps _ _ _).mpr
    ⟨htl, htw.trans hlen⟩)
  change q ∣ coeff t.1 ts * afac t.1 at hdiv
  rcases hp.2 _ _ hdiv with hc | hf
  · have hz : (Nat.cast (coeff t.1 ts) : R) = 0 :=
      (IsCharP.natCast_eq_zero_iff q _).mpr (Nat.dvd_iff_mod_eq_zero.mp hc)
    rw [hz, zero_mul]
  · have hz : ∀ y ∈ List.ofFn x, y ^ q = 0 := by
      intro y hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      exact hx i
    rw [mon_vanish _ _ (htl.trans List.length_ofFn.symm) hz ((prime_afac_iff hp _).mp hf),
      mul_zero]

/-! ## Scaled inverse Cartan matrices -/

open Frame

def eCartan (n : Nat) :=
  if n = 6 then Roots.cartanE6 else if n = 7 then Roots.cartanE7 else Roots.cartanE8

def eIndex (n : Nat) := if n = 6 then 3 else if n = 7 then 2 else 1

def scaledInverse (n : Nat) : Roots.Rows :=
  if n = 6 then [
    [4,3,5,6,4,2], [3,6,6,9,6,3], [5,6,10,12,8,4], [6,9,12,18,12,6],
    [4,6,8,12,10,5], [2,3,4,6,5,4]]
  else if n = 7 then [
    [4,4,6,8,6,4,2], [4,7,8,12,9,6,3], [6,8,12,16,12,8,4], [8,12,16,24,18,12,6],
    [6,9,12,18,15,10,5], [4,6,8,12,10,8,4], [2,3,4,6,5,4,3]]
  else [
    [4,5,7,10,8,6,4,2], [5,8,10,15,12,9,6,3], [7,10,14,20,16,12,8,4],
    [10,15,20,30,24,18,12,6], [8,12,16,24,20,15,10,5],
    [6,9,12,18,15,12,8,4], [4,6,8,12,10,8,6,3], [2,3,4,6,5,4,3,2]]

theorem inverse_data (n : Nat) (hn : Valid ⟨.E,n⟩) :
    0 < eIndex n ∧ eIndex n ≤ h ⟨.E,n⟩ ∧
    ∀ i j : Fin n, 0 < rows n (scaledInverse n) i j ∧
      combine (rows n (eCartan n)) (rows n (scaledInverse n) i) j = axis (eIndex n) i j := by
  change n = 6 ∨ n = 7 ∨ n = 8 at hn
  rcases hn with rfl | rfl | rfl <;> decide +kernel

theorem e_good_prime (n : Nat) (hn : Valid ⟨.E,n⟩) (c : List Nat → Int)
    {q : Nat} (hp : Prime q) (hq : h ⟨.E,n⟩ < q) :
    q ∣ Frame.frameGcd ⟨.E,n⟩ c (Frame.rows n
      (if n = 6 then Roots.cartanE6 else if n = 7 then Roots.cartanE7 else Roots.cartanE8)) ↔
    q ∣ mixed ⟨.E,n⟩ c := by
  obtain ⟨hd, hh, he⟩ := inverse_data n hn
  apply frameGcd_good_prime _ _ _ (eIndex n) _ hp
  · exact fun hdiv => Nat.not_le_of_lt hq (Nat.le_trans (Nat.le_of_dvd hd hdiv) hh)
  · exact fun i => ⟨rows n (scaledInverse n) i, funext (fun j => (he i j).2)⟩

theorem scaled_coordinates (n : Nat) (hn : Valid ⟨.E,n⟩) (x : V n) (i : Fin n) :
    total (List.finRange n) (fun k =>
      rows n (scaledInverse n) i k * Torus.dot (rows n (eCartan n) k) x) =
    (eIndex n : Int) * x i := by
  let A := rows n (eCartan n)
  let B := rows n (scaledInverse n) i
  have h : combine A B = axis (eIndex n) i := funext (fun j => ((inverse_data n hn).2.2 i j).2)
  calc
    _ = total (List.finRange n) (fun j => combine A B j * x j) := by
      change total (List.finRange n) (fun k => B k *
        total (List.finRange n) (fun j => A k j * x j)) = _
      simp only [combine, ← total_mul, ← total_mul_right, Int.mul_assoc]
      rw [total_exchange]
    _ = _ := by
      rw [h, total, sumI_single _ _ i (List.nodup_finRange n) (List.mem_finRange i)]
      · simp [axis]
      · intro j _ hne
        simp [axis, Ne.symm hne]

theorem total_mono (l : List (Fin n)) (x y : V n) (he : ∀ i, x i ≤ y i) :
    total l x ≤ total l y := by
  induction l with
  | nil => exact Int.le_refl _
  | cons i l ih => exact Int.add_le_add (he i) ih

theorem total_tight (l : List (Fin n)) (x y : V n) (he : ∀ i, x i ≤ y i)
    (ht : total l y ≤ total l x) : ∀ i ∈ l, y i = x i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    change y i + total l y ≤ x i + total l x at ht
    have := he i
    have := total_mono l x y he
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hm
    · omega
    · exact ih (by omega) j hm

/-- Positivity of the scaled inverse turns inequalities on the simple
pairings into coordinatewise inequalities. Equal total height forces
equality in every coordinate. -/
theorem e_dominant (n : Nat) (hn : Valid ⟨.E,n⟩) (rho : V n)
    (hp : ∀ i, Torus.dot (rows n (eCartan n) i) rho = 2) :
    ∀ x, (∀ i, 2 ≤ Torus.dot (rows n (eCartan n) i) x) → ht x ≤ ht rho → x = rho := by
  intro x hx he
  have hd : 0 < (eIndex n : Int) := by have := (inverse_data n hn).1; omega
  have hle (i : Fin n) : rho i ≤ x i := by
    apply Int.le_of_mul_le_mul_left _ hd
    rw [← scaled_coordinates n hn rho i, ← scaled_coordinates n hn x i]
    apply total_mono
    intro k
    rw [hp]
    exact Int.mul_le_mul_of_nonneg_left (hx k) (Int.le_of_lt ((inverse_data n hn).2.2 i k).1)
  funext i
  exact total_tight (List.finRange n) rho x hle he i (List.mem_finRange i)

end BilinearRankAndCoxeter.Coxeter.Torus

namespace BilinearRankAndCoxeter.Coxeter.Torus

open Frame
variable {n : Nat} {A : Fin n → V n}

/-- The symmetric Cartan form is invariant under the simple reflections. -/
def pairing (A : Fin n → V n) (u v : V n) : Int :=
  dot u (fun i => dot (A i) v)

theorem pairing_basis (A : Fin n → V n) (i : Fin n) (x : V n) :
    pairing A (basis i) x = dot (A i) x := by
  unfold pairing
  have he (a b : V n) : dot a b = dot b a := by simp only [dot, Int.mul_comm]
  rw [he, Weyl.dt_basis]

theorem pairing_move (symm : ∀ i j, A i j = A j i) (i : Fin n) (r x : V n) :
    pairing A r (refl A i x) = pairing A (refl A i r) x := by
  have he (a b : V n) : dot a b = dot b a := by simp only [dot, Int.mul_comm]
  have e : (fun j => dot (A j) (refl A i x)) =
      plus (fun j => dot (A j) x) (smul (-dot (A i) x) (A i)) := by
    funext j
    rw [refl, Weyl.dt_plus, Weyl.dt_smul_basis, symm j i, Int.mul_comm (A i j)]
    rfl
  have scale (a : Int) : dot r (smul a (A i)) = a * dot (A i) r := by
    rw [he, dot, dot]
    simp only [List.sum_eq_foldr, smul, Int.mul_assoc]
    exact total_mul _ _ _
  unfold pairing
  rw [e, Weyl.dt_plus, scale, he (refl A i r), refl, Weyl.dt_plus, Weyl.dt_smul_basis,
    he (fun j => dot (A j) x) r, Int.neg_mul, Int.mul_neg]

theorem pairing_peak {rho : V n} (pair : ∀ i, dot (A i) rho = 2) (r : V n) :
    pairing A r rho = ht r * 2 := by
  simp only [pairing, pair]
  simp only [dot, ht, List.sum_eq_foldr]
  exact total_mul_right (List.finRange n) r 2

/-- Bound every root pairing on the orbit. In the simple-root case
a reflection changes the sign. Every other positive root is permuted. -/
theorem e_bound {P : List (V n)} {rho : V n} {h : Nat}
    (flip : ∀ i, ∃ L, P.Perm (basis i :: L) ∧ (L.map (refl A i)).Perm L)
    (pair : ∀ i, dot (A i) rho = 2) (diag : ∀ i, A i i = 2)
    (symm : ∀ i j, A i j = A j i) (pos : ∀ r ∈ P, 0 < ht r)
    (high : ∀ r ∈ P, ht r ≤ (h : Int) - 1) :
    ∀ x, Orbit (refl A) rho x → ∀ i, (dot (A i) x).natAbs ≤ 2 * (h-1) := by
  have all (x : V n) (hx : Orbit (refl A) rho x) :
      ∀ r ∈ P, (pairing A r x).natAbs ≤ 2 * (h-1) := by
    induction hx with
    | start =>
      intro r hr
      rw [pairing_peak pair]
      have := high r hr
      have := pos r hr
      omega
    | @step x i _ ih =>
      intro r hr
      obtain ⟨L, hp, hm⟩ := flip i
      rw [pairing_move symm]
      rcases List.mem_cons.mp (hp.mem_iff.mp hr) with rfl | hl
      · rw [Weyl.r_self diag]
        have he : pairing A (neg (basis i)) x = -pairing A (basis i) x := by
          unfold pairing
          have comm (a b : V n) : dot a b = dot b a := by simp only [dot, Int.mul_comm]
          rw [comm (neg _), Weyl.dt_neg, comm _ (basis i)]
        rw [he, Int.natAbs_neg]
        exact ih _ hr
      · apply ih
        exact hp.mem_iff.mpr (List.mem_cons.mpr
          (.inr (hm.mem_iff.mp (List.mem_map.mpr ⟨r, hl, rfl⟩))))
  intro x hx i
  obtain ⟨L,hL,_⟩ := flip i
  rw [← pairing_basis]
  exact all x hx _ (hL.mem_iff.mpr List.mem_cons_self)

end BilinearRankAndCoxeter.Coxeter.Torus


/-! ## FiniteTypes -/

/-! # Exceptional Cartan matrices, positive roots and twice the Weyl vectors -/
namespace BilinearRankAndCoxeter.Coxeter.Torus

def A6 : Fin 6 → V 6 := Frame.rows 6 Roots.cartanE6
def P6 : List (V 6) := (Roots.positiveE6.map (List.map Int.toNat)).map (parse 6)
def rho6 : V 6 := peak P6

def A7 : Fin 7 → V 7 := Frame.rows 7 Roots.cartanE7
def P7 : List (V 7) := (Roots.positiveE7.map (List.map Int.toNat)).map (parse 7)
def rho7 : V 7 := peak P7

def A8 : Fin 8 → V 8 := Frame.rows 8 Roots.cartanE8
def P8 : List (V 8) := (Roots.positiveE8.map (List.map Int.toNat)).map (parse 8)
def rho8 : V 8 := peak P8

end BilinearRankAndCoxeter.Coxeter.Torus


/-! ## FiniteRoots -/

/-! # Finite simple-reflection certificates for the exceptional diagrams -/

namespace BilinearRankAndCoxeter.Coxeter.Torus

variable {n h : Nat} {A : Fin n → V n} {P : List (V n)} {rho : V n}

local instance finiteEq : DecidableEq (V n) := fun x y =>
  if he : ∀ i, x i = y i then isTrue (funext he)
  else isFalse (fun hx => he (fun i => congrFun hx i))

abbrev FlipCheck (A : Fin n → V n) (P : List (V n)) :=
  ∀ i : Fin n, basis i ∈ P ∧
    ((P.erase (basis i)).map (refl A i)).Perm (P.erase (basis i))

theorem flip_checked (hc : FlipCheck A P) (i : Fin n) :
    ∃ L, P.Perm (basis i :: L) ∧ (L.map (refl A i)).Perm L :=
  ⟨_, List.perm_cons_erase (hc i).1, (hc i).2⟩

theorem DenData.simple_mem (d : DenData A P rho h) (i : Fin n) : basis i ∈ P := by
  obtain ⟨L, he, _⟩ := d.flip i
  exact he.mem_iff.mpr List.mem_cons_self

theorem signed_cons (v : V n) (L : List (V n)) :
    ((v :: L) ++ (v :: L).map neg).Perm (v :: neg v :: (L ++ L.map neg)) :=
  List.Perm.cons _ List.perm_middle

/-- On the signed root list only the pair of opposite simple roots
requires a swap; the other two lists are permuted separately. -/
theorem DenData.signed_perm (d : DenData A P rho h) (i : Fin n) :
    ((P ++ P.map neg).map (refl A i)).Perm (P ++ P.map neg) := by
  obtain ⟨L, he, hl⟩ := d.flip i
  have hp := (he.append (he.map neg)).trans (signed_cons (basis i) L)
  apply (hp.map (refl A i)).trans
  apply List.Perm.trans _ hp.symm
  rw [List.map_cons, List.map_cons, Weyl.r_neg, Weyl.r_self d.diag,
    Weyl.neg_twice, List.map_append]
  have hn : ((L.map neg).map (refl A i)).Perm (L.map neg) := by
    have hh := hl.map neg
    simpa only [List.map_map, Function.comp_def, Weyl.r_neg] using hh
  exact (List.Perm.cons _ (List.Perm.cons _ (hl.append hn))).trans (List.Perm.swap _ _ _)

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384


theorem pos6 : ∀ r ∈ P6, 0 < ht r := by decide +kernel
theorem pair6 : ∀ i, dot (A6 i) rho6 = 2 := by decide +kernel
theorem diag6 : ∀ i, A6 i i = 2 := by decide +kernel
theorem symm6 : ∀ i j, A6 i j = A6 j i := by decide +kernel
theorem high6 : ∀ r ∈ P6, ht r ≤ (12 : Int) - 1 := by decide +kernel
theorem flip6 : ∀ i, ∃ L, P6.Perm (basis i :: L) ∧ (L.map (refl A6 i)).Perm L :=
  flip_checked (by decide +kernel)

theorem pos7 : ∀ r ∈ P7, 0 < ht r := by decide +kernel
theorem pair7 : ∀ i, dot (A7 i) rho7 = 2 := by decide +kernel
theorem diag7 : ∀ i, A7 i i = 2 := by decide +kernel
theorem symm7 : ∀ i j, A7 i j = A7 j i := by decide +kernel
theorem high7 : ∀ r ∈ P7, ht r ≤ (18 : Int) - 1 := by decide +kernel
theorem flip7 : ∀ i, ∃ L, P7.Perm (basis i :: L) ∧ (L.map (refl A7 i)).Perm L :=
  flip_checked (by decide +kernel)

theorem pos8 : ∀ r ∈ P8, 0 < ht r := by decide +kernel
theorem pair8 : ∀ i, dot (A8 i) rho8 = 2 := by decide +kernel
theorem diag8 : ∀ i, A8 i i = 2 := by decide +kernel
theorem symm8 : ∀ i j, A8 i j = A8 j i := by decide +kernel
theorem high8 : ∀ r ∈ P8, ht r ≤ (30 : Int) - 1 := by decide +kernel
theorem flip8 : ∀ i, ∃ L, P8.Perm (basis i :: L) ∧ (L.map (refl A8 i)).Perm L :=
  flip_checked (by decide +kernel)

end BilinearRankAndCoxeter.Coxeter.Torus


/-! ## FiniteSquares -/

/-! # Height descent and sums of squared simple pairings -/

namespace BilinearRankAndCoxeter.Coxeter.Torus

variable {n h : Nat} {A : Fin n → V n} {P : List (V n)} {rho : V n}

theorem DenData.reachable (d : DenData A P rho h)
    (step : ∀ r ∈ P, ∃ i, 0 < dot (A i) r) (r : V n) (hr : r ∈ P) :
    ∃ i, Orbit (refl A) (basis i) r := by
  obtain ⟨i, hi⟩ := step r hr
  obtain ⟨L, he, hl⟩ := d.flip i
  rcases List.mem_cons.mp (he.subset hr) with e | hm
  · subst r
    exact ⟨i, .start⟩
  · have hf : refl A i r ∈ P :=
      he.symm.subset (List.mem_cons_of_mem _ (hl.subset (List.mem_map.mpr ⟨r, hm, rfl⟩)))
    have pos := d.pos _ hf
    have lt : (ht (refl A i r)).toNat < (ht r).toNat := by
      rw [refl, Weyl.ht_plus, Weyl.ht_smul_basis] at pos ⊢
      omega
    obtain ⟨j, hj⟩ := DenData.reachable d step _ hf
    exact ⟨j, (Weyl.r_twice d.diag i r) ▸ Orbit.step i hj⟩
termination_by (ht r).toNat

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

theorem descent6 : ∀ r ∈ P6, ∃ i, 0 < dot (A6 i) r := by decide +kernel

theorem sq6 : ∀ i,
    ((P6 ++ P6.map neg).map fun v => dot (A6 i) v * dot (A6 i) v).sum =
      ((4 * BilinearRankAndCoxeter.Coxeter.h ⟨.E,6⟩ : Nat) : Int) := by decide +kernel

theorem descent7 : ∀ r ∈ P7, ∃ i, 0 < dot (A7 i) r := by decide +kernel

theorem sq7 : ∀ i,
    ((P7 ++ P7.map neg).map fun v => dot (A7 i) v * dot (A7 i) v).sum =
      ((4 * BilinearRankAndCoxeter.Coxeter.h ⟨.E,7⟩ : Nat) : Int) := by decide +kernel

theorem descent8 : ∀ r ∈ P8, ∃ i, 0 < dot (A8 i) r := by decide +kernel

theorem sq8 : ∀ i,
    ((P8 ++ P8.map neg).map fun v => dot (A8 i) v * dot (A8 i) v).sum =
      ((4 * BilinearRankAndCoxeter.Coxeter.h ⟨.E,8⟩ : Nat) : Int) := by decide +kernel

end BilinearRankAndCoxeter.Coxeter.Torus


/-! ## FiniteProperties -/

/-! # Weyl-denominator hypotheses for the three E diagrams -/

namespace BilinearRankAndCoxeter.Coxeter.Torus

theorem den6 : DenData A6 P6 rho6 12 where
  top := rfl
  pos := pos6
  pair := pair6
  flip := flip6
  diag := diag6
  bound := e_bound (h := 12) flip6 pair6 diag6 symm6 pos6 high6
  dominant := e_dominant 6 (by simp [Valid]) rho6 pair6

theorem reach6 : ∀ r ∈ P6, ∃ i, Orbit (refl A6) (basis i) r :=
  den6.reachable descent6

theorem den7 : DenData A7 P7 rho7 18 where
  top := rfl
  pos := pos7
  pair := pair7
  flip := flip7
  diag := diag7
  bound := e_bound (h := 18) flip7 pair7 diag7 symm7 pos7 high7
  dominant := e_dominant 7 (by simp [Valid]) rho7 pair7

theorem reach7 : ∀ r ∈ P7, ∃ i, Orbit (refl A7) (basis i) r :=
  den7.reachable descent7

theorem den8 : DenData A8 P8 rho8 30 where
  top := rfl
  pos := pos8
  pair := pair8
  flip := flip8
  diag := diag8
  bound := e_bound (h := 30) flip8 pair8 diag8 symm8 pos8 high8
  dominant := e_dominant 8 (by simp [Valid]) rho8 pair8

theorem reach8 : ∀ r ∈ P8, ∃ i, Orbit (refl A8) (basis i) r :=
  den8.reachable descent8

end BilinearRankAndCoxeter.Coxeter.Torus


/-! ## Frobenius -/

/-! # Frobenius in any commutative ring of prime characteristic -/
namespace BilinearRankAndCoxeter.Coxeter.Torus
open Lean.Grind Semiring CommSemiring
open AddCommMonoid (zero_add add_left_comm)

def bin : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => bin n k + bin n (k+1)

theorem bin_succ (n k : Nat) : bin (n+1) (k+1) = bin n k + bin n (k+1) := rfl

theorem bin_zero (n : Nat) : bin n 0 = 1 := by cases n <;> rfl

theorem bin_past (n k : Nat) (h : n < k) : bin n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [bin, ih k (by omega), ih (k+1) (by omega)]

theorem bin_diag (n : Nat) : bin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bin, ih, bin_past n (n+1) (by omega)]

theorem bin_weight (n k : Nat) :
    (k+1)*bin (n+1) (k+1) = (n+1)*bin n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [bin_past 1 _ (by omega), bin_past 0 _ (by omega), Nat.mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [bin_succ (n+1) 0, bin_zero, Nat.one_mul, Nat.mul_one]
      have t := ih 0
      rw [Nat.one_mul, bin_zero, Nat.mul_one] at t
      omega
    | succ k =>
      rw [bin, Nat.mul_add, ih (k+1), Nat.succ_mul (k+1), ih k,
        Nat.succ_mul (n+1), bin_succ n k, Nat.mul_add]
      omega

theorem bin_dvd {p : Nat} (hp : Prime p) {k : Nat} (pos : 0 < k) (lt : k < p) :
    p ∣ bin p k := by
  have w : p ∣ k * bin p k := by
    cases k with
    | zero => omega
    | succ k =>
      cases p with
      | zero => omega
      | succ p =>
        rw [bin_weight]
        exact Nat.dvd_mul_right _ _
  exact (hp.2 k (bin p k) w).resolve_left (fun t => Nat.not_le_of_lt lt (Nat.le_of_dvd pos t))

variable {R : Type} [CommRing R]

def accum (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => accum f n + f n

theorem accum_succ (f : Nat → R) (n : Nat) : accum f (n+1) = accum f n + f n := rfl

theorem accum_head (f : Nat → R) (n : Nat) :
    accum f (n+1) = f 0 + accum (fun k => f (k+1)) n := by
  induction n with
  | zero => rw [accum, accum, accum, zero_add, add_zero]
  | succ n ih => rw [accum, ih, accum_succ (fun k => f (k+1)), add_assoc]

theorem accum_mul (f : Nat → R) (a : R) (n : Nat) :
    accum f n * a = accum (fun k => f k * a) n := by
  induction n with
  | zero => rw [accum, accum, zero_mul]
  | succ n ih => rw [accum, right_distrib, ih, accum_succ (fun k => f k * a)]

theorem accum_congr (f g : Nat → R) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    accum f n = accum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accum, accum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem accum_add (f g : Nat → R) (n : Nat) :
    accum f n + accum g n = accum (fun k => f k + g k) n := by
  induction n with
  | zero => rw [accum, accum, accum, zero_add]
  | succ n ih =>
    rw [accum, accum_succ g, accum_succ (fun k => f k + g k), ← ih,
      add_assoc, add_assoc, add_left_comm (f n)]

theorem accum_zero (f : Nat → R) (n : Nat) (h : ∀ i, i < n → f i = 0) :
    accum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accum, ih (fun i hi => h i (by omega)), h n (by omega), zero_add]

attribute [local instance] Semiring.natCast

def bt (x y : R) (n k : Nat) : R := (OfNat.ofNat (α := R) (bin n k)) * x^k * y^(n-k)

theorem bt_first (x y : R) (n : Nat) : bt x y n 0 = y^n := by
  rw [bt, bin_zero, pow_zero, one_mul, one_mul, Nat.sub_zero]

theorem bt_last (x y : R) (n : Nat) : bt x y n n = x^n := by
  rw [bt, bin_diag, one_mul, Nat.sub_self, pow_zero, mul_one]

theorem bt_middle (x y : R) (n k : Nat) (h : k < n) :
    bt x y n (k+1) * y + bt x y n k * x = bt x y (n+1) (k+1) := by
  unfold bt
  rw [bin_succ, ofNat_add, right_distrib, right_distrib,
    Nat.add_sub_add_right, add_comm _ (_ * x)]
  have e : n - k = n - (k+1) + 1 := by omega
  rw [mul_assoc _ (y ^ (n - (k+1))) y, ← pow_succ, ← e, pow_succ x k]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem binomial (x y : R) (n : Nat) :
    (x + y)^n = accum (bt x y n) (n+1) := by
  induction n with
  | zero => rw [pow_zero, accum_succ, accum, zero_add, bt_first, pow_zero]
  | succ n ih =>
    rw [pow_succ, ih, add_comm x y, left_distrib, accum_mul, accum_mul,
      accum_head (fun k => bt x y n k * y) n, accum_succ (fun k => bt x y n k * x) n,
      accum_succ (bt x y (n+1)) (n+1), accum_head (bt x y (n+1)) n,
      bt_first, bt_last, bt_first, bt_last, pow_succ x n, pow_succ y n,
      ← add_assoc, add_assoc (y ^ n * y) (accum _ n) (accum _ n), accum_add]
    rw [accum_congr _ _ n (bt_middle x y n)]

theorem frobenius {p : Nat} (hp : Prime p) [IsCharP R p] (x y : R) :
    (x+y)^p = x^p + y^p := by
  rw [binomial, accum_succ, bt_last, add_comm]
  have h : accum (bt x y p) p = y^p := by
    have hp2 := hp.1
    have en : p = (p-1)+1 := by omega
    calc
      _ = accum (bt x y p) ((p-1)+1) := congrArg (accum (bt x y p)) en
      _ = _ := by
        rw [accum_head, bt_first, accum_zero, add_zero]
        intro i hi
        have hy : (OfNat.ofNat (α := R) (bin p (i+1))) = 0 :=
          (IsCharP.ofNat_eq_zero_iff p _).mpr
            (Nat.dvd_iff_mod_eq_zero.mp (bin_dvd hp (by omega) (by omega)))
        rw [bt, hy, zero_mul, zero_mul]
  rw [h]

end BilinearRankAndCoxeter.Coxeter.Torus


/-! ## GroupRing -/

/-!
# Convolution operators on the finite torus

We realize the monomials as translations on coefficient functions.
The ambient commutative ring is the center of the algebra of linear
operators commuting with all translations. Applying such an operator to
the point mass at zero recovers the constant coefficient at zero.
-/

namespace BilinearRankAndCoxeter.Coxeter.Torus

open Lean.Grind Semiring CommSemiring Ring
open AddCommMonoid (zero_add add_left_comm)
open AddCommGroup (neg_add neg_neg neg_zero add_neg_cancel)

attribute [local instance] Ring.intCast Semiring.natCast

namespace Conv

abbrev Position (n : Nat) (F : Type) := Fin n → F
abbrev Coeff (n : Nat) (F : Type) := Position n F → F
abbrev Op (n : Nat) (F : Type) := Coeff n F → Coeff n F

variable {F : Type} [CommRing F] {n : Nat}

def addF (x y : Coeff n F) : Coeff n F := fun i => x i + y i
def scale (c : F) (x : Coeff n F) : Coeff n F := fun i => c * x i
def offset (v : V n) (i : Position n F) : Position n F := fun k => i k + Int.cast (v k)
def shift (v : V n) (x : Coeff n F) : Coeff n F := fun i => x (offset v i)

structure Linear (T : Op n F) : Prop where
  add : ∀ x y, T (addF x y) = addF (T x) (T y)
  scalar : ∀ c x, T (scale c x) = scale c (T x)
  equiv : ∀ v x, T (shift v x) = shift v (T x)

structure Central (n : Nat) (F : Type) [CommRing F] where
  act : Op n F
  lin : Linear act
  center : ∀ T : Op n F, Linear T → ∀ x, act (T x) = T (act x)

theorem ext {A B : Central n F} (e : ∀ x i, A.act x i = B.act x i) : A = B := by
  have eq : A.act = B.act := funext (fun x => funext (e x))
  cases A
  cases B
  cases eq
  rfl

def translation (v : V n) : Central n F where
  act := shift v
  lin := {
    add := fun _ _ => rfl
    scalar := fun _ _ => rfl
    equiv := by
      intro w x
      funext i
      apply congrArg x
      funext k
      simp only [offset, add_assoc]
      rw [add_comm (Int.cast (v k))]
  }
  center := fun _ h x => (h.equiv v x).symm

def scalarOp (c : F) : Central n F where
  act := scale c
  lin := {
    add := by
      intro x y
      funext i
      exact left_distrib c (x i) (y i)
    scalar := by
      intro d x
      funext i
      exact mul_left_comm c d (x i)
    equiv := fun _ _ => rfl
  }
  center := fun _ h x => (h.scalar c x).symm

def addOp (A B : Central n F) : Central n F where
  act := fun x => addF (A.act x) (B.act x)
  lin := {
    add := by
      intro x y
      rw [A.lin.add, B.lin.add]
      funext i
      simp only [addF, add_assoc, add_left_comm]
    scalar := by
      intro c x
      rw [A.lin.scalar, B.lin.scalar]
      funext i
      exact (left_distrib c _ _).symm
    equiv := by
      intro v x
      rw [A.lin.equiv, B.lin.equiv]
      rfl
  }
  center := by
    intro T h x
    rw [A.center T h, B.center T h, h.add]

def mulOp (A B : Central n F) : Central n F where
  act := fun x => A.act (B.act x)
  lin := {
    add := by intro x y; rw [B.lin.add, A.lin.add]
    scalar := by intro c x; rw [B.lin.scalar, A.lin.scalar]
    equiv := by intro v x; rw [B.lin.equiv, A.lin.equiv]
  }
  center := by intro T h x; rw [B.center T h, A.center T h]

instance : Add (Central n F) := ⟨addOp⟩
instance : Mul (Central n F) := ⟨mulOp⟩
instance : Neg (Central n F) := ⟨fun A => scalarOp (-1) * A⟩
instance : Sub (Central n F) := ⟨fun A B => A + -B⟩
instance (k : Nat) : OfNat (Central n F) k := ⟨scalarOp (OfNat.ofNat k)⟩
instance : NatCast (Central n F) := ⟨fun k => scalarOp (OfNat.ofNat k)⟩
instance : IntCast (Central n F) := ⟨fun k => scalarOp (Int.cast k)⟩
instance : SMul Nat (Central n F) := ⟨fun k A => OfNat.ofNat k * A⟩
instance : SMul Int (Central n F) := ⟨fun k A => scalarOp (Int.cast k) * A⟩

def power (A : Central n F) : Nat → Central n F
  | 0 => 1
  | k+1 => power A k * A

instance : HPow (Central n F) Nat (Central n F) := ⟨power⟩

theorem act_add (A B : Central n F) (x : Coeff n F) (i : Position n F) :
    (A + B).act x i = A.act x i + B.act x i := rfl

theorem act_mul (A B : Central n F) (x : Coeff n F) :
    (A * B).act x = A.act (B.act x) := rfl

theorem act_neg (A : Central n F) (x : Coeff n F) (i : Position n F) :
    (-A).act x i = -A.act x i := by
  change (-1 : F) * A.act x i = _
  rw [neg_mul, one_mul]

theorem act_zero (x : Coeff n F) (i : Position n F) :
    (0 : Central n F).act x i = 0 := zero_mul _

theorem act_one (x : Coeff n F) (i : Position n F) :
    (1 : Central n F).act x i = x i := one_mul _

theorem central_comm (A B : Central n F) : A * B = B * A := by
  apply ext
  intro x i
  exact congrFun (A.center B.act B.lin x) i

instance : CommSemiring (Central n F) where
  add_zero := by
    intro A; apply ext; intro x i
    rw [act_add, act_zero, add_zero]
  add_comm := by
    intro A B; apply ext; intro x i
    exact add_comm (A.act x i) (B.act x i)
  add_assoc := by
    intro A B C; apply ext; intro x i
    exact add_assoc (A.act x i) (B.act x i) (C.act x i)
  mul_assoc := by
    intro A B C; apply ext; intro x i; rfl
  mul_comm := central_comm
  mul_one := by
    intro A; apply ext; intro x i
    rw [act_mul, funext (act_one x)]
  left_distrib := by
    intro A B C; apply ext; intro x i
    exact congrFun (A.lin.add (B.act x) (C.act x)) i
  zero_mul := by
    intro A; apply ext; intro x i
    rw [act_mul, act_zero, act_zero]
  one_mul := by
    intro A; apply ext; intro x i
    exact act_one (A.act x) i
  right_distrib := by
    intro A B C; apply ext; intro x i; rfl
  mul_zero := by
    intro A; rw [central_comm]; apply ext; intro x i
    rw [act_mul, act_zero, act_zero]
  pow_zero := by intro _; rfl
  pow_succ := by intro _ _; rfl
  ofNat_succ := by
    intro k; apply ext; intro x i
    change OfNat.ofNat (k+1) * x i = OfNat.ofNat k * x i + 1 * x i
    rw [ofNat_succ, right_distrib]

instance : CommRing (Central n F) where
  neg_add_cancel := by
    intro A; apply ext; intro x i
    rw [act_add, act_neg, act_zero, neg_add_cancel]
  sub_eq_add_neg := by intro _ _; rfl
  neg_zsmul := by
    intro k A; apply ext; intro x i
    rw [act_neg]
    change Int.cast (-k) * A.act x i = -(Int.cast k * A.act x i)
    rw [intCast_neg, neg_mul]
  zsmul_natCast_eq_nsmul := by
    intro k A; apply ext; intro x i
    change Int.cast (k : Int) * A.act x i = OfNat.ofNat k * A.act x i
    rw [intCast_natCast, ← ofNat_eq_natCast]
  intCast_ofNat := by
    intro k
    exact congrArg scalarOp (Ring.intCast_ofNat k)
  intCast_neg := by
    intro k; apply ext; intro x i
    rw [act_neg]
    change Int.cast (-k) * x i = -(Int.cast k * x i)
    rw [intCast_neg, neg_mul]

theorem scalar_injective (a b : F) (h : (scalarOp a : Central n F) = scalarOp b) :
    a = b := by
  have e := congrArg (fun A : Central n F => A.act (fun _ => 1) (fun _ => 0)) h
  change a * 1 = b * 1 at e
  rw [mul_one, mul_one] at e
  exact e

instance {q : Nat} [IsCharP F q] : IsCharP (Central n F) q :=
  IsCharP.mk' _ _ fun k => by
    change scalarOp (OfNat.ofNat k : F) = (scalarOp 0 : Central n F) ↔ _
    rw [← IsCharP.ofNat_eq_zero_iff (α := F) q k]
    exact ⟨scalar_injective _ _, congrArg scalarOp⟩

theorem translation_zero : translation (zeroV n) = (1 : Central n F) := by
  apply ext
  intro x i
  rw [act_one]
  change x (offset (zeroV n) i) = x i
  apply congrArg x
  funext k
  rw [offset, zeroV, intCast_zero, add_zero]

theorem translation_add (v w : V n) :
    translation (plus v w) = (translation v : Central n F) * translation w := by
  apply ext
  intro x i
  change x (offset (plus v w) i) = x (offset w (offset v i))
  apply congrArg x
  funext k
  simp only [offset, plus, intCast_add, add_assoc]

def origin (n : Nat) (F : Type) [CommRing F] : Position n F := fun _ => 0

noncomputable def pointMass (i : Position n F) : F := by
  classical
  exact if ∀ k, i k = 0 then 1 else 0

noncomputable def constant (A : Central n F) : Central n F :=
  scalarOp (A.act pointMass (origin n F))

theorem constant_add (A B : Central n F) : constant (A+B) = constant A + constant B := by
  apply ext
  intro x i
  change (A.act pointMass (origin n F) + B.act pointMass (origin n F)) * x i = _
  rw [right_distrib]
  rfl

theorem constant_zero : constant (0 : Central n F) = 0 := by
  unfold constant
  rw [act_zero]
  rfl

variable {q : Nat} [IsCharP F q]

theorem translation_period (v : V n) : translation (smul q v) = (1 : Central n F) := by
  have hq : Int.cast (q : Int) = (0 : F) := by
    rw [Ring.intCast_natCast, IsCharP.natCast_eq_zero_iff q, Nat.mod_self]
  apply ext
  intro x i
  rw [act_one]
  change x (offset (smul q v) i) = x i
  apply congrArg x
  funext k
  rw [offset, smul, intCast_mul, hq, zero_mul, add_zero]

theorem offset_origin (v : V n) :
    (∀ i, offset v (origin n F) i = 0) ↔ cong q v (zeroV n) := by
  simp only [offset, origin, zero_add, cong, zeroV, Int.sub_zero, Int.dvd_iff_emod_eq_zero,
    IsCharP.intCast_eq_zero_iff q]

theorem constant_translation (v : V n) (h : cong q v (zeroV n)) :
    constant (translation v : Central n F) = 1 := by
  classical
  change scalarOp (pointMass (offset v (origin n F))) = _
  rw [pointMass, ite_eq_left ((offset_origin (F := F) v).mpr h)]
  rfl

theorem constant_translation_ne (v : V n) (h : ¬ cong q v (zeroV n)) :
    constant (translation v : Central n F) = 0 := by
  classical
  change scalarOp (pointMass (offset v (origin n F))) = _
  rw [pointMass, ite_eq_right (fun he => h ((offset_origin (F := F) v).mp he))]
  rfl

noncomputable def model (n : Nat) (F : Type) [CommRing F] [IsCharP F q] (hp : Prime q) :
    Algebra n q (Central n F) where
  X := translation
  unit := translation_zero
  add := translation_add
  period := translation_period
  ct := constant
  ct_add := constant_add
  ct_zero := constant_zero
  ct_hit := constant_translation
  ct_miss := constant_translation_ne
  frob := frobenius hp

end Conv

theorem exists_algebra (n : Nat) {q : Nat} (hp : Prime q) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsCharP R q), Nonempty (Algebra n q R) := by
  have pos := hp.1
  letI : NeZero q := ⟨by omega⟩
  exact ⟨Conv.Central n (Fin q), inferInstance, inferInstance, ⟨Conv.model n (Fin q) hp⟩⟩

end BilinearRankAndCoxeter.Coxeter.Torus


/-! ## Covariant -/

/-! # A Weyl-equivariant system of linear coordinates on the finite torus -/

namespace BilinearRankAndCoxeter.Coxeter.Torus.Transfer
open Lean.Grind Semiring Ring
open AddCommMonoid (zero_add)
attribute [local instance] Ring.intCast
variable {R : Type} [CommRing R] {n : Nat}

def coord (A : Fin n → V n) (S : List (V n)) (X : V n → R) (i : Fin n) : R :=
  (S.map fun a => Int.cast (dot (A i) a) * X (plus a a)).sum

def F (A : Fin n → V n) (S : List (V n)) (X : V n → R) (r : V n) : R :=
  ((List.finRange n).map fun i => Int.cast (r i) * coord A S X i).sum

theorem F_basis (A : Fin n → V n) (S : List (V n)) (X : V n → R) (i : Fin n) :
    F A S X (basis i) = coord A S X i := by
  rw [F, Weyl.sum_one _ _ i (List.nodup_finRange _) (List.mem_finRange i)]
  · simp only [basis, ite_true, intCast_one, one_mul]
  · intro j _ h
    rw [basis, ite_eq_right h, intCast_zero, zero_mul]

theorem F_pairing (A : Fin n → V n) (S : List (V n)) (X : V n → R) (r : V n) :
    F A S X r = (S.map (fun a => Int.cast (pairing A r a) * X (plus a a))).sum := by
  induction S with
  | nil =>
    simp only [F, coord, List.map_nil, List.sum_nil, mul_zero]
    exact eval_sum_zero _ _ (fun _ _ => rfl)
  | cons a S ih =>
    have piece (l : List (Fin n)) :
        (l.map (fun i => Int.cast (r i) * (Int.cast (dot (A i) a) * X (plus a a)))).sum =
        Int.cast ((l.map (fun i => r i * dot (A i) a)).sum) * X (plus a a) := by
      induction l with
      | nil => simp only [List.map_nil, List.sum_nil, intCast_zero, zero_mul]
      | cons i l ihl =>
        simp only [List.map_cons, List.sum_cons, intCast_add, intCast_mul, right_distrib,
          mul_assoc, ihl]
    simp only [F, coord, List.map_cons, List.sum_cons, left_distrib, eval_sum_add, piece] at *
    rw [ih]
    rfl

theorem sum_perm {α : Type} {l m : List α} (p : l.Perm m) (f : α → R) :
    (l.map f).sum = (m.map f).sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | swap x y t =>
    simp only [List.map_cons, List.sum_cons]
    exact AddCommMonoid.add_left_comm _ _ _

theorem F_refl {A : Fin n → V n} {S : List (V n)}
    (hd : ∀ i, A i i = 2) (hs : ∀ i j, A i j = A j i) (i : Fin n)
    (he : (S.map (refl A i)).Perm S) (X : V n → R) (r : V n) :
    F A S X (refl A i r) = F A S (fun a => X (refl A i a)) r := by
  rw [F_pairing, F_pairing,
    ← sum_perm he (fun a => Int.cast (pairing A (refl A i r) a) * X (plus a a))]
  simp only [List.map_map, Function.comp_def, ← pairing_move hs, Weyl.r_twice hd, Weyl.r_plus]

end BilinearRankAndCoxeter.Coxeter.Torus.Transfer


/-! ## Scalar -/

/-! A scalar cancellation argument that also applies to nonreduced rings. -/
namespace BilinearRankAndCoxeter.Coxeter.Torus.Transfer
open Lean.Grind Semiring CommSemiring
attribute [local instance] Semiring.natCast

theorem coprime_prime {q c : Nat} (hp : Prime q) (hc : ¬ q ∣ c) :
    Nat.gcd c q = 1 := by
  obtain ⟨k, he⟩ := Nat.gcd_dvd_right c q
  have hq : q ∣ Nat.gcd c q * k := he ▸ Nat.dvd_refl q
  have hn : ¬ q ∣ Nat.gcd c q := fun h => hc (Nat.dvd_trans h (Nat.gcd_dvd_left c q))
  have hd := (hp.2 _ _ hq).resolve_left hn
  have hk : 0 < k := by
    have := hp.1
    by_cases hz : k = 0
    · rw [hz, Nat.mul_zero] at he
      omega
    · omega
  apply Nat.eq_one_of_dvd_one
  apply (Nat.mul_dvd_mul_iff_right hk).mp
  rw [Nat.one_mul, ← he]
  exact hd

theorem gcd_ann {R : Type} [CommRing R] (a b : Nat) (z : R)
    (ha : Nat.cast a * z = 0) (hb : Nat.cast b * z = 0) :
    Nat.cast (Nat.gcd a b) * z = 0 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => rw [Nat.gcd_zero_left]; exact hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have h := congrArg (fun k : Nat => Nat.cast k * z) (Nat.mod_add_div b a)
    change Nat.cast (b % a + a * (b / a)) * z = Nat.cast b * z at h
    have e : (Nat.cast (b % a + a * (b / a)) : R) =
        Nat.cast (b % a) + Nat.cast a * Nat.cast (b / a) := by
      exact (Semiring.natCast_add (α := R) (b % a) (a * (b / a))).trans (congrArg (fun t : R => Nat.cast (b % a) + t)
        (natCast_mul a (b / a)))
    rw [e, right_distrib, mul_comm (Nat.cast a),
      mul_assoc, ha, mul_zero, add_zero, hb] at h
    exact h

/-- A q-th power equal to a scalar prime to q cannot annihilate a
    nonzero element, even when other elements of the algebra are nilpotent. -/
theorem scalar_ann {q : Nat} {R : Type} [CommRing R] [IsCharP R q]
    (hp : Prime q) {c : Nat} (hc : ¬ q ∣ c) {u z : R}
    (hu : u ^ q = Nat.cast c) (hz : u*z = 0) : z = 0 := by
  have ha : Nat.cast c * z = 0 := by
    rw [← hu]
    have h := hp.1
    cases q with
    | zero => omega
    | succ k => rw [pow_succ, mul_assoc, hz, mul_zero]
  have hb : Nat.cast q * z = 0 := by
    rw [(IsCharP.natCast_eq_zero_iff q q).mpr (Nat.mod_self q), zero_mul]
  have ht := gcd_ann c q z ha hb
  rwa [coprime_prime hp hc, natCast_one, one_mul] at ht

end BilinearRankAndCoxeter.Coxeter.Torus.Transfer


/-! ## Transfer -/

/-! # From the alternating denominator to polynomial coefficients

Substitute a linear combination of translations for each coordinate.
For the root r this gives the sum of (r,a) X(2a) over all signed roots a.
Pairing terms across the reflection in r factors twice this sum as
(X(r) - X(-r)) times a multiplier whose qth power is the scalar 4h.
This argument works in the group ring even though that ring has zero divisors.
-/
namespace BilinearRankAndCoxeter.Coxeter.Torus.Transfer
open Lean.Grind Semiring CommSemiring Ring
open AddCommMonoid (zero_add add_left_comm)
open AddCommGroup (neg_zero neg_neg neg_add)
open Weyl (r_plus r_neg dt_plus dt_basis dt_smul_basis)
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] {n q : Nat}

structure Char (n q : Nat) (R : Type) [CommRing R] where
  X : V n → R
  unit : X (zeroV n) = 1
  add : ∀ v w, X (plus v w) = X v * X w
  pow : ∀ v, X v ^ q = 1

variable (B : Algebra n q R)
theorem powers (v : V n) (j : Nat) : B.X v ^ j = B.X (smul j v) := by
  induction j with
  | zero =>
    rw [pow_zero,show smul (↑(0:Nat)) v = zeroV n by funext i; simp [smul,zeroV],B.unit]
  | succ j ih =>
    rw [pow_succ,ih,← B.add]
    congr 1
    funext i
    simp [plus,smul,Int.add_mul]

def original : Char n q R := ⟨B.X,B.unit,B.add, fun v => (powers B v q).trans (B.period v)⟩

def twist (X : Char n q R) (A : Fin n → V n) (i : Fin n) : Char n q R where
  X a := X.X (refl A i a)
  unit := by rw [Weyl.r_zero,X.unit]
  add a b := by rw [r_plus,X.add]
  pow a := X.pow _

theorem pow_zero' (hp : Prime q) : (0:R)^q = 0 := by
  have := hp.1
  rw [← Nat.sub_add_cancel (show 1 ≤ q by omega),pow_succ,mul_zero]

theorem pow_neg (B : Algebra n q R) (hp : Prime q) (x : R) : (-x)^q = -(x^q) := by
  have h := B.frob (-x) x
  rw [neg_add_cancel,pow_zero' hp] at h
  calc
    _ = (-x)^q + (x^q + -(x^q)) := by rw [add_comm (x^q),neg_add_cancel,add_zero]
    _ = _ := by rw [← add_assoc,← h,zero_add]

theorem pow_int (B : Algebra n q R) (hp : Prime q) (c : Int) :
    (Int.cast c : R)^q = Int.cast c := by
  have hn (j : Nat) : (Nat.cast j : R)^q = Nat.cast j := by
    induction j with
    | zero => rw [natCast_zero,pow_zero' hp]
    | succ j ih => rw [natCast_succ,B.frob,ih,one_pow]
  cases c with
  | ofNat j => rw [show Int.ofNat j = (j:Int) from rfl,intCast_natCast,hn]
  | negSucc j =>
    rw [show Int.negSucc j = -((j+1:Nat):Int) from rfl,intCast_neg,pow_neg B hp,
      intCast_natCast,hn]

theorem telescope_nat (B : Algebra n q R) (hp : Prime q) (X : Char n q R) (r : V n)
    (k : Nat) (a b : V n) (he : ∀ i, a i = b i + 2*(k:Int)*r i) :
    ∃ u : R, X.X a - X.X b = u * (X.X r - X.X (neg r)) ∧ u^q = Nat.cast k := by
  induction k generalizing a with
  | zero =>
    have h : a = b := by funext i; simpa using he i
    refine ⟨0,?_,?_⟩
    · rw [h,sub_eq_add_neg,add_comm,neg_add_cancel,zero_mul]
    · rw [pow_zero' hp,natCast_zero]
  | succ k ih =>
    let y := plus a (neg r)
    let z := plus y (neg r)
    have h : plus y r = a := by funext i; simp only [y,plus,neg]; omega
    obtain ⟨u,hu,hu'⟩ := ih z (by
      intro i
      simp only [z,y,plus,neg,he,Int.natCast_succ,Int.mul_add,Int.add_mul,Int.mul_one]
      omega)
    refine ⟨X.X y + u,?_,?_⟩
    · rw [right_distrib,← hu,sub_eq_add_neg (X.X r),left_distrib,mul_neg,← X.add,h,
        ← X.add,sub_eq_add_neg,sub_eq_add_neg,add_assoc,← add_assoc (-X.X z),
        neg_add_cancel,zero_add]
    · rw [B.frob,X.pow,hu',natCast_succ,add_comm]

theorem telescope (B : Algebra n q R) (hp : Prime q) (X : Char n q R) (r : V n)
    (c : Int) (a b : V n) (he : ∀ i, a i = b i + 2*c*r i) :
    ∃ u : R, X.X a - X.X b = u * (X.X r - X.X (neg r)) ∧ u^q = Int.cast c := by
  cases c with
  | ofNat k =>
    rw [show Int.ofNat k = (k:Int) from rfl,intCast_natCast]
    exact telescope_nat B hp X r k a b he
  | negSucc k =>
    rw [show Int.negSucc k = -((k+1:Nat):Int) from rfl] at *
    obtain ⟨u,hu,hu'⟩ := telescope_nat B hp X r (k+1) b a (by
      intro i
      rw [he,Int.mul_neg,Int.neg_mul]
      omega)
    refine ⟨-u,?_,?_⟩
    · rw [neg_mul,← hu,sub_eq_add_neg,sub_eq_add_neg,neg_add,neg_neg,add_comm]
    · rw [pow_neg B hp,hu',intCast_neg,intCast_natCast]

variable {A : Fin n → V n} {S : List (V n)}

theorem combine_terms (B : Algebra n q R) (hp : Prime q) (X : Char n q R)
    (hd : ∀ i, A i i = 2) (i : Fin n) (S : List (V n)) :
    ∃ u : R,
      coord A S X.X i + coord A (S.map (refl A i)) X.X i =
        u * (X.X (basis i) - X.X (neg (basis i))) ∧
      u^q = Int.cast ((S.map fun v => dot (A i) v * dot (A i) v).sum) := by
  induction S with
  | nil =>
    refine ⟨0,?_,?_⟩
    · simp [coord,zero_mul,add_zero]
    · rw [pow_zero' hp,List.map_nil,List.sum_nil,intCast_zero]
  | cons a S ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    let c := dot (A i) a
    let y := refl A i a
    obtain ⟨v,hv,hv'⟩ := telescope B hp X (basis i) c (plus a a) (plus y y) (by
      intro j
      simp only [y,refl,plus,smul,Int.neg_mul,c,Int.mul_assoc]
      omega)
    have hneg : dot (A i) y = -c := by
      rw [show y = refl A i a from rfl,refl,dt_plus,dt_smul_basis,hd]
      unfold c
      omega
    refine ⟨Int.cast c * v + u,?_,?_⟩
    · rw [right_distrib,← hu,mul_assoc,← hv,sub_eq_add_neg,left_distrib,mul_neg]
      rw [List.map_cons]
      change Int.cast c * X.X (plus a a) + coord A S X.X i +
        (Int.cast (dot (A i) y) * X.X (plus y y) + coord A (S.map (refl A i)) X.X i) = _
      rw [hneg,intCast_neg,neg_mul,add_assoc,add_left_comm (coord A S X.X i),← add_assoc]
    · rw [B.frob,mul_pow,pow_int B hp,hv',hu',List.map_cons,List.sum_cons,
        intCast_add,intCast_mul]

theorem factor (B : Algebra n q R) (hp : Prime q) {c : Nat}
    (hd : ∀ i, A i i = 2) (hs : ∀ i j, A i j = A j i)
    (he : ∀ i, (S.map (refl A i)).Perm S)
    (hc : ∀ i, ((S.map fun v => dot (A i) v * dot (A i) v).sum) = (c:Int))
    {r : V n} {j : Fin n} (hr : Orbit (refl A) (basis j) r) (X : Char n q R) :
    ∃ u : R, F A S X.X r + F A S X.X r = u * (X.X r - X.X (neg r)) ∧
      u ^ q = Nat.cast c := by
  induction hr generalizing X with
  | start =>
    obtain ⟨u,hu,hv⟩ := combine_terms B hp X hd j S
    have e : coord A (S.map (refl A j)) X.X j = coord A S X.X j :=
      sum_perm (he j) _
    rw [e] at hu
    rw [hc,intCast_natCast] at hv
    rw [F_basis]
    exact ⟨u,hu,hv⟩
  | step i _ ih =>
    rw [F_refl hd hs i (he i),← r_neg]
    exact ih (twist X A i)

theorem coord_pow (B : Algebra n q R) (hp : Prime q) (X : Char n q R)
    (A : Fin n → V n) (i : Fin n) (S : List (V n)) :
    (coord A S X.X i)^q = Int.cast ((S.map fun v => dot (A i) v).sum) := by
  induction S with
  | nil => simp [coord,pow_zero' hp,intCast_zero]
  | cons a S ih =>
    change (Int.cast (dot (A i) a) * X.X (plus a a) + coord A S X.X i)^q = _
    rw [B.frob,mul_pow,pow_int B hp,X.pow,mul_one,ih,List.map_cons,List.sum_cons,intCast_add]

theorem nilpotent (B : Algebra n q R) (hp : Prime q) (X : Char n q R)
    (A : Fin n → V n) (P : List (V n)) (i : Fin n) :
    (coord A (P ++ P.map neg) X.X i)^q = 0 := by
  have negsum (L : List (V n)) : ((L.map neg).map (dot (A i))).sum =
      -(L.map (dot (A i))).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,
        List.sum_cons,Weyl.dt_neg,ih,Int.neg_add]
  rw [coord_pow B hp,List.map_append,List.sum_append,negsum,Int.add_right_neg,intCast_zero]

theorem replace_factors [IsCharP R q] (hp : Prime q) {c : Nat} (hc : ¬ q ∣ c)
    {α : Type} (f g : α → R) (L : List α)
    (h : ∀ r ∈ L, ∃ u : R, f r + f r = u * g r ∧ u^q = Nat.cast c)
    (z : R) (hz : (L.map f).prod * z = 0) : (L.map g).prod * z = 0 := by
  induction L generalizing z with
  | nil => exact hz
  | cons r L ih =>
    obtain ⟨u,hu,hpow⟩ := h r (by simp)
    rw [List.map_cons,List.prod_cons,mul_assoc] at hz ⊢
    have h' : (f r + f r) * ((L.map f).prod * z) = 0 := by
      rw [right_distrib,hz,add_zero]
    rw [hu,mul_assoc] at h'
    have h'' := scalar_ann hp hc hpow h'
    rw [mul_left_comm] at h'' ⊢
    exact ih (fun a ha => h a (List.mem_cons.mpr (.inr ha))) _ h''

theorem prod_append (a b : List R) : (a ++ b).prod = a.prod * b.prod := by
  induction a with
  | nil => rw [List.nil_append,List.prod_nil,one_mul]
  | cons x a ih => rw [List.cons_append,List.prod_cons,List.prod_cons,ih,mul_assoc]

theorem survives [IsCharP R q] (B : Algebra n q R) (hp : Prime q) {c : Nat}
    (hnd : ¬ q ∣ c) (hd : ∀ i, A i i = 2) (hs : ∀ i j, A i j = A j i)
    (he : ∀ i, (S.map (refl A i)).Perm S)
    (hc : ∀ i, ((S.map fun v => dot (A i) v * dot (A i) v).sum) = (c:Int))
    (rs : List (List Nat))
    (hr : ∀ r ∈ rs.map (parse n), ∃ j, Orbit (refl A) (basis j) r)
    (hne : (((rs.map (parse n)).map fun r => B.X r - B.X (neg r)).prod)^2 ≠ 0) :
    ((rs ++ rs).map (linear (coord A S B.X))).prod ≠ 0 := by
  intro hz
  let f := F A S B.X
  let g := fun r => B.X r - B.X (neg r)
  let P := rs.map (parse n)
  have ht (r) (hr' : r ∈ P) : ∃ u : R, f r + f r = u * g r ∧ u^q = Nat.cast c := by
    obtain ⟨j,hj⟩ := hr r hr'
    exact factor B hp hd hs he hc hj (original B)
  have hh : (P.map f).prod = (rs.map (linear (coord A S B.X))).prod := by
    rw [show P = rs.map (parse n) from rfl,List.map_map]
    rfl
  rw [List.map_append,prod_append,← hh] at hz
  have h₁ := replace_factors hp hnd f g P ht _ hz
  rw [mul_comm] at h₁
  have h₂ := replace_factors hp hnd f g P ht _ h₁
  rw [pow_two] at hne
  exact hne h₂

end BilinearRankAndCoxeter.Coxeter.Torus.Transfer
