/- Homogeneous rooted layer counts. This is an obstruction to scalar
inequalities alone. No realization as a graph is asserted. -/

namespace OddGirth.Profile

def N (k : Nat) := 100*(2*k+1)
def j (k : Nat) := (k-1)/2

/-- Counts of vertices at each distance, then prefix sums. -/
def x (k i : Nat) :=
  if i = 0 then 1 else if i = 1 then 199 else if i = 2 then 273
  else if i ≤ j k then 150 else if i = j k + 1 then 176
  else if i < k then 202 else 155 + 52*j k - 2*k

def S (k i : Nat) :=
  if i = 0 then 1 else if i = 1 then 200
  else if i ≤ j k then 173 + 150*i
  else if i < k then 202*i + 147 - 52*j k else N k

/-- Boundary edge counts between successive layers. -/
def e (k i : Nat) :=
  if i = 0 then 199 else if i = 1 then 39402
  else if i ≤ j k then 14925 else 20099

def inside (k : Nat) := (199*x k k - 20099)/2

private theorem tall {k i : Nat} (hk : 6 ≤ k) (hi : 2 ≤ i) : 150 ≤ x k i := by
  unfold x j
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> omega

private theorem capacity {k i : Nat} (hk : 6 ≤ k) :
    e k i ≤ x k i * x k (i+1) := by
  by_cases h : i = 0
  · subst i; simp [e, x]
  by_cases h' : i = 1
  · subst i; simp [e, x]
  apply Nat.le_trans _ (Nat.mul_le_mul (tall hk (show 2 ≤ i by omega))
    (tall hk (show 2 ≤ i+1 by omega)))
  simp [e, h, h']
  split <;> decide

private theorem partialSum {k i : Nat} (hk : 6 ≤ k) (hi : i < k) :
    S k (i+1) = S k i + x k (i+1) ∧ S k i < N k := by
  have jlo : 2 ≤ j k := by unfold j; omega
  by_cases h : i = 0
  · subst i; simp [x,S,N]; omega
  by_cases h' : i = 1
  · subst i; simp [x,S,N,jlo]; omega
  have a : i+1 ≠ 0 := by omega
  have b : i+1 ≠ 1 := by omega
  have c : i+1 ≠ 2 := by omega
  simp only [x,S,h,h',a,b,c,hi,if_false,if_true]
  unfold j N at *
  repeat' first | omega | split

private theorem degree {k i : Nat} (hk : 6 ≤ k) (hi : i+1 < k) :
    e k i + e k (i+1) = 199*x k (i+1) := by
  unfold e x j
  repeat' first | omega | split

private theorem reserve {n t : Nat} (ht : t ≤ n) :
    t*(2*n-t) + (n-t)*(n-t) = n*n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 2*(t+d)-t = t+2*d by omega, show t+d-t = d by omega]
  grind only

private theorem gap {k i : Nat} (hk : 6 ≤ k) (hi : i < k) :
    20000*(S k i*(2*N k-S k i)) < e k i * (N k*N k) := by
  have b := (partialSum hk hi).2
  have eq := reserve (Nat.le_of_lt b)
  have pos : 0 < N k * N k := Nat.mul_pos (by unfold N; omega) (by unfold N; omega)
  by_cases h : i = 0
  · subst i
    change 20000*(1*(2*N k-1)) < 199*(N k*N k)
    have u := Nat.mul_le_mul_right (N k) (show 1300 ≤ N k by unfold N; omega)
    omega
  by_cases h' : i = 1
  · subst i
    change 20000*_ < 39402*(N k*N k)
    omega
  by_cases m : i ≤ j k
  · have upper : 11*N k ≤ 20*(N k - S k i) := by
      simp [S,h,h',m,N]
      unfold j at m
      omega
    have z := Nat.mul_self_le_mul_self upper
    rw [show 11*N k*(11*N k) = 121*(N k*N k) by grind only,
        show 20*(N k-S k i)*(20*(N k-S k i)) =
          400*((N k-S k i)*(N k-S k i)) by grind only] at z
    rw [show e k i = 14925 by simp [e,h,h',m]]
    omega
  · rw [show e k i = 20099 by simp [e,h,h',m]]
    omega

private theorem mant {b z : Nat} (hz : 199 ≤ z) (hb : 20099 + 2*b = 199*z) :
    4*b ≤ z*z := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hz
  have id : 398*(199+d)+d*d = (199+d)*(199+d)+39601 := by grind only
  omega

/-- The last layer can absorb its remaining degree without violating
the scalar Mantel bound, even imposing integrality. -/
private theorem terminal {k : Nat} (hk : 6 ≤ k) :
    e k (k-1) + 2*inside k = 199*x k k ∧ 4*inside k ≤ x k k*x k k := by
  have a : e k (k-1) = 20099 := by
    simp [e, show k-1 ≠ 0 by omega, show k-1 ≠ 1 by omega,
      show ¬ k-1 ≤ j k by unfold j; omega]
  have b : x k k = 155 + 52*j k - 2*k := by
    simp [x, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
      show ¬ k ≤ j k by unfold j; omega, show k ≠ j k+1 by unfold j; omega]
  have c : 199 ≤ x k k := by rw [b]; unfold j; omega
  rw [a]
  have f : 20099 + 2*inside k = 199*x k k := by
    unfold inside
    rw [b]
    unfold j
    omega
  exact ⟨f,mant c f⟩

/-- The specified layer, edge and degree constraints are compatible
with failure of the sharp ball-removal inequality at EVERY radius. -/
theorem obstruction (k : Nat) (hk : 6 ≤ k) :
    x k 0 = 1 ∧ x k 1 = 199 ∧ S k 0 = 1 ∧ S k k = N k ∧ e k 0 = 199 ∧
    (∀ i, i < k → S k (i+1) = S k i + x k (i+1) ∧ S k i < N k ∧
       e k i ≤ x k i * x k (i+1) ∧
       20000*(S k i*(2*N k-S k i)) < e k i * (N k*N k)) ∧
    (∀ i, i+1 < k → e k i + e k (i+1) = 199*x k (i+1)) ∧
    e k (k-1) + 2*inside k = 199*x k k ∧ 4*inside k ≤ x k k*x k k := by
  have last : S k k = N k := by
    unfold S j
    repeat' first | omega | split
  exact ⟨rfl,rfl,rfl,last,rfl,fun i hi =>
    ⟨(partialSum hk hi).1,(partialSum hk hi).2,capacity hk,gap hk hi⟩,
    fun _ hi => degree hk hi, terminal hk⟩

#print axioms obstruction
end OddGirth.Profile
