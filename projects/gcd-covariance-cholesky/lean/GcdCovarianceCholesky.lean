import Init

namespace GcdCovarianceCholesky

-- Natural arithmetic for cleared denominators and absolute magnitudes.
theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem shuffle (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [assoc, ← assoc b, Nat.mul_comm b c, assoc, assoc]

theorem young (a b : Nat) : a*b+a*b ≤ a*a+b*b := by
  have step (u v : Nat) (h : u ≤ v) : u*v+u*v ≤ u*u+v*v := by
    obtain ⟨k, hk⟩ := Nat.le.dest h
    subst v
    rw [dist, Nat.mul_add, Nat.mul_add k, Nat.mul_comm k u,
        Nat.add_assoc, Nat.add_left_comm (u*k) (u*u), Nat.add_assoc (u*u) (u*k)]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _) _
  cases Nat.le_total a b with
  | inl h => exact step a b h
  | inr h => rw [Nat.mul_comm a b, Nat.add_comm (a*a)]; exact step b a h

def dot (a b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a n*b n + dot a b n

theorem cross (a b : Nat → Nat) (u v n : Nat) :
    u*v*dot a b n + u*v*dot a b n ≤ u*u*dot b b n + v*v*dot a a n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [dot, dot, dot, Nat.mul_add, Nat.mul_add (u*u), Nat.mul_add (v*v),
        Nat.add_add_add_comm, Nat.add_add_add_comm (u*u*_) ]
    apply Nat.add_le_add _ ih
    rw [Nat.mul_comm (a n) (b n), shuffle, shuffle u u, shuffle v v]
    exact young _ _

theorem cauchy (a b : Nat → Nat) (n : Nat) :
    dot a b n * dot a b n ≤ dot a a n * dot b b n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [dot, dot, dot, dist, dist (a n*a n), Nat.mul_add, Nat.mul_add (dot a b n),
        Nat.mul_add (a n*a n), Nat.mul_add (dot a a n), shuffle,
        Nat.mul_comm (dot a b n) (a n*b n), Nat.mul_comm (dot a a n) (b n*b n),
        Nat.add_assoc, Nat.add_assoc (a n*a n*_), ← Nat.add_assoc (a n*b n*_),
        ← Nat.add_assoc (a n*a n*dot b b n)]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (cross a b _ _ n) ih)

def signedSum (t : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => t n + signedSum t n

-- Repeat atom d exactly J₂(d) times. For H divisible by all J₂(d)
-- and y = Lᵀ S⁻¹ x integral, take a = |y|, b = H |M[d,r]| / J₂(d),
-- t = y H M[d,r] / J₂(d). The sum is H x_r / r by inversion.
theorem schur (a b : Nat → Nat) (t : Nat → Int) (n : Nat)
    (atoms : ∀ i, (t i).natAbs = a i * b i) :
    (signedSum t n).natAbs * (signedSum t n).natAbs ≤ dot a a n * dot b b n := by
  have sub (u v : Nat) : (Int.subNatNat u v).natAbs ≤ u+v := by
    unfold Int.subNatNat
    generalize h : v - u = k
    cases k with
    | zero => exact Nat.le_trans (Nat.sub_le u v) (Nat.le_add_right _ _)
    | succ k =>
      have e := Nat.sub_le v u
      rw [h] at e
      exact Nat.le_trans e (Nat.le_add_left _ _)
  have tri (u v : Int) : (u+v).natAbs ≤ u.natAbs + v.natAbs := by
    cases u with
    | ofNat i =>
      cases v with
      | ofNat j => exact Nat.le_refl _
      | negSucc j => exact sub i (j+1)
    | negSucc i =>
      cases v with
      | ofNat j => rw [Nat.add_comm]; exact sub j (i+1)
      | negSucc j =>
        change (i+j).succ.succ ≤ i.succ+j.succ
        rw [Nat.add_succ, Nat.succ_add]
        exact Nat.le_refl _
  have bound (k : Nat) : (signedSum t k).natAbs ≤ dot a b k := by
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      rw [signedSum, dot, ← atoms]
      exact Nat.le_trans (tri _ _) (Nat.add_le_add (Nat.le_refl _) ih)
  exact Nat.le_trans (Nat.mul_le_mul (bound n) (bound n)) (cauchy a b n)

-- Indices start at zero. T represents the unit upper triangular Lᵀ.
def energy (w : Nat → Nat) (y : Nat → Int) : Nat → Nat
  | 0 => 0
  | n+1 => energy w y n + w n * (y n).natAbs * (y n).natAbs

theorem ldlPSD (w : Nat → Nat) (T : (Nat → Int) → Nat → Int)
    (x : Nat → Int) (n : Nat) : 0 ≤ energy w (T x) n :=
  Nat.zero_le _

theorem ldlStrict (w : Nat → Nat) (T : (Nat → Int) → Nat → Int)
    (x : Nat → Int) (n : Nat)
    (unitTri : ∀ i, i < n → (∀ j, i < j → j < n → x j = 0) → T x i = x i)
    (pos : ∀ i, i < n → 0 < w i)
    (nz : ∃ i, i < n ∧ x i ≠ 0) : 0 < energy w (T x) n := by
  induction n with
  | zero =>
    obtain ⟨i,hi,_⟩ := nz
    exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rw [energy]
    cases Decidable.em (x n = 0) with
    | inl h =>
      apply Nat.lt_of_lt_of_le _ (Nat.le_add_right _ _)
      apply ih
      · intro i hi ht
        apply unitTri i (Nat.lt_succ_of_lt hi)
        intro j hj hjn
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hjn) with
        | inl e => exact e.symm ▸ h
        | inr l => exact ht j hj l
      · exact fun i hi => pos i (Nat.lt_succ_of_lt hi)
      · obtain ⟨i,hi,hx⟩ := nz
        exact ⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun e => hx (e.symm ▸ h)), hx⟩
    | inr h =>
      have p : 0 < (x n).natAbs := by
        generalize x n = v at h ⊢
        cases v with
        | ofNat m =>
          cases m with
          | zero => exact False.elim (h rfl)
          | succ m => exact Nat.succ_pos _
        | negSucc m => exact Nat.succ_pos _
      rw [unitTri n (Nat.lt_succ_self _) (fun j hj hjn =>
        False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ hjn) hj))]
      exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (pos n (Nat.lt_succ_self _)) p) p)
        (Nat.le_add_left _ _)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Matrix := Nat → Nat → Int
def block (n : Nat) := (List.range (n-1)).map (· + 2)
-- Möbius values for the finite checks on 1 through 10.
def mu (i : Nat) : Int :=
  if i == 1 || i == 6 || i == 10 then 1 else
  if i == 2 || i == 3 || i == 5 || i == 7 then -1 else 0
def jordan (d : Nat) : Int :=
  ((List.range d).map fun t =>
    let e := t+1
    if d%e == 0 then mu (d/e) * e * e else 0).sum
def L : Matrix := fun i d => if i%d == 0 then 1 else 0
def M : Matrix := fun d i => if d%i == 0 then mu (d/i) else 0
def G : Matrix := fun i j => (Int.ofNat (Nat.gcd i j))^2 - 1
def entries (n : Nat) (A B : Matrix) : Bool :=
  (block n).all fun i => (block n).all fun j => decide (A i j = B i j)

theorem mobius :
    entries 10 (fun i j => ((block 10).map fun d => L i d * M d j).sum)
      (fun i j => if i == j then 1 else 0) = true := by decide

theorem jordanGram :
    entries 10 G (fun i j => ((block 10).map fun d => L i d * jordan d * L j d).sum)
      = true := by decide

-- Laplace expansion along the first remaining row.
def det (A : Matrix) : List Nat → List Nat → Int
  | [], _ => 1
  | i::rows, cols => (cols.zipIdx.map fun (j,k) =>
      (if k%2 == 0 then 1 else -1) * A i j * det A rows (cols.erase j)).sum

def smith (n : Nat) : Prop :=
  let I := block n
  let P := (I.map jordan).prod
  let F := (I.map Int.ofNat).prod
  -- B = 43200 K, with 60 divisible by every index through 6.
  let B : Matrix := fun i j => G i j * (60 / Int.ofNat i) * (60 / Int.ofNat j)
  det G I I = P ∧ det B I I * 12^(n-1) * F^2 = 43200^(n-1) * P

theorem smith2 : smith 2 := by unfold smith; decide
theorem smith3 : smith 3 := by unfold smith; decide
theorem smith4 : smith 4 := by unfold smith; decide
theorem smith5 : smith 5 := by unfold smith; decide
theorem smith6 : smith 6 := by unfold smith; decide

def quadratic (n : Nat) (A : Matrix) (x : Nat → Int) :=
  ((block n).map fun i => ((block n).map fun j => x i * A i j * x j).sum).sum

-- N=3, critical c=35/11, direction proportional to G⁻¹ 1.
theorem negative :
    35 < 4*11 ∧ quadratic 3 (fun i j => G i j - 3)
      (fun i => if i == 2 then 8 else 3) = -99 ∧ (-99 : Int) < 0 := by decide

-- At r=2 on [2,6], the dual row is 2(1,0,-1,0,-1).
-- Check reconstruction against every input basis vector.
theorem coordinateDual :
    (block 6).all (fun i => decide
      (((block 6).map fun d => M d 2 * L i d).sum = if i == 2 then 1 else 0)) = true ∧
    ((block 6).map fun d => M d 2 * M d 2 * (24 / jordan d)).sum = 11 := by decide
#print axioms assoc
#print axioms dist
#print axioms shuffle
#print axioms young
#print axioms cross
#print axioms cauchy
#print axioms schur
#print axioms ldlPSD
#print axioms ldlStrict
#print axioms mobius
#print axioms jordanGram
#print axioms smith2
#print axioms smith3
#print axioms smith4
#print axioms smith5
#print axioms smith6
#print axioms negative
#print axioms coordinateDual

end GcdCovarianceCholesky
