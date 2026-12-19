import Init

/-!
A uniform finite sieve inequality for counting large smooth components.
The main theorem works for pairwise coprime moduli and any label function
that is positive and divisible by each modulus hitting the given integer.
-/

namespace Sieve461

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | a+1, k+1 => choose a (k+1) + choose a k

theorem choose_above {a k : Nat} (h : a < k) : choose a k = 0 := by
  induction a generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ a ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih (by omega), ih (by omega)]

theorem choose_diag (k : Nat) : choose k k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [choose, choose_above (by omega), ih]

theorem choose_shift (a k : Nat) :
    (k + 1) * choose a (k+1) = (a - k) * choose a k := by
  induction a generalizing k with
  | zero => simp [choose]
  | succ a ih =>
    cases k with
    | zero =>
      have ha := ih 0
      simp [choose] at ha ⊢
      exact ha
    | succ k =>
      by_cases h : a ≤ k
      · rw [choose_above (by omega), Nat.sub_eq_zero_of_le (by omega)]
        simp
      have hsub : a-k = a-(k+1)+1 := by omega
      have hsucc : a+1-(k+1) = a-k := by omega
      rw [choose, Nat.mul_add, ih, choose.eq_3 a k, hsucc, Nat.mul_add]
      have hk := ih k
      rw [hsub] at hk ⊢
      grind

/-- One negative correction term suffices to count exact hits. -/
theorem pointwise (a k : Nat) :
    choose a k ≤ (if a = k then 1 else 0) + (k+1) * choose a (k+1) := by
  rw [choose_shift]
  by_cases h : a = k
  · simp [h, choose_diag]
  by_cases hl : a < k
  · rw [choose_above hl]; omega
  have hh := Nat.mul_le_mul_right (choose a k) (show 1 ≤ a-k by omega)
  rw [Nat.one_mul] at hh
  omega

/-- The list has one entry per choice of k indices, keeping multiplicities. -/
def products : List Nat → Nat → List Nat
  | _, 0 => [1]
  | [], _+1 => []
  | p::B, k+1 => products B (k+1) ++ (products B k).map (p * ·)

def hits (B : List Nat) (m : Nat) :=
  (B.filter (fun p => decide (p ∣ m))).length

theorem hits_cons (p m : Nat) (B : List Nat) :
    hits (p::B) m = if p ∣ m then hits B m + 1 else hits B m := by
  by_cases hp : p ∣ m <;> simp [hits, hp]

theorem hits_append (A B : List Nat) (m : Nat) :
    hits (A ++ B) m = hits A m + hits B m := by
  simp [hits]

theorem coprime_products {p : Nat} {B : List Nat}
    (h : ∀ q ∈ B, Nat.Coprime p q) (k : Nat) :
    ∀ d ∈ products B k, Nat.Coprime p d := by
  induction B generalizing k with
  | nil =>
    cases k <;> simp [products]
  | cons q B ih =>
    cases k with
    | zero => simp [products]
    | succ k =>
      have hq : Nat.Coprime p q := h q (by simp)
      have ht : ∀ r ∈ B, Nat.Coprime p r := fun r hr => h r (by simp [hr])
      intro d hd
      rw [products, List.mem_append, List.mem_map] at hd
      rcases hd with hd | ⟨e, he, rfl⟩
      · exact ih ht _ _ hd
      · exact hq.mul_right (ih ht _ _ he)

theorem hits_map {p m : Nat} {A : List Nat}
    (h : ∀ q ∈ A, Nat.Coprime p q) :
    hits (A.map (p * ·)) m = if p ∣ m then hits A m else 0 := by
  induction A with
  | nil => simp [hits]
  | cons q A ih =>
    have heq : p*q ∣ m ↔ p ∣ m ∧ q ∣ m := by
      constructor
      · intro hd
        exact ⟨Nat.dvd_trans (Nat.dvd_mul_right p q) hd,
               Nat.dvd_trans (Nat.dvd_mul_left q p) hd⟩
      · rintro ⟨hp, hq⟩
        exact (h q (by simp)).mul_dvd_of_dvd_of_dvd hp hq
    rw [List.map_cons, hits_cons, hits_cons, ih (fun q hq => h q (by simp [hq]))]
    by_cases hp : p ∣ m <;> simp [heq, hp]

/-- The factorial moment at a single row equals its number of product hits. -/
theorem factorial_identity {B : List Nat} (h : B.Pairwise Nat.Coprime) (m k : Nat) :
    hits (products B k) m = choose (hits B m) k := by
  induction B generalizing k with
  | nil => cases k <;> simp [hits, products, choose]
  | cons p B ih =>
    rw [List.pairwise_cons] at h
    cases k with
    | zero => simp [products, hits, choose]
    | succ k =>
      rw [products, hits_append, hits_map (coprime_products h.1 k), ih h.2, ih h.2, hits_cons]
      by_cases hp : p ∣ m <;> simp [hp, choose]

/-- Sum over the interval n+1,...,n+t. -/
def block (n : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => block n f t + f (n+t+1)

theorem floor_step {d : Nat} (hd : 0 < d) (x : Nat) :
    x/d + (if d ∣ x+1 then 1 else 0) = (x+1)/d := by
  have hlt : (x+1)/d < x/d+2 := by
    apply (Nat.div_lt_iff_lt_mul hd).2
    have hs := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self (x/d))
    rw [Nat.succ_mul] at hs
    rw [Nat.add_mul, Nat.two_mul]
    omega
  by_cases hm : d ∣ x+1
  · have he : (x+1)/d*d = x+1 := Nat.div_mul_cancel hm
    have := (Nat.div_lt_iff_lt_mul hd).2 (show x < (x+1)/d*d by omega)
    rw [ite_eq_left hm]
    omega
  · have hneq : (x+1)/d*d ≠ x+1 := by
      intro he
      exact hm ⟨(x+1)/d, by rw [Nat.mul_comm]; exact he.symm⟩
    have := Nat.div_mul_le_self (x+1) d
    have hle := (Nat.le_div_iff_mul_le hd).2 (show (x+1)/d*d ≤ x by omega)
    have hge := Nat.div_le_div_right (c:=d) (show x ≤ x+1 by omega)
    rw [ite_eq_right hm]
    omega

theorem hits_pos {A : List Nat} (h : ∀ d ∈ A, 0 < d) (x : Nat) :
    (A.map (fun d => x/d)).sum + hits A (x+1) =
      (A.map (fun d => (x+1)/d)).sum := by
  induction A with
  | nil => simp [hits]
  | cons d A ih =>
    have hs := floor_step (h d (by simp)) x
    have hi := ih (fun d hd => h d (by simp [hd]))
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hits_cons]
    split <;> split at hs <;> omega

theorem sum_floors {A : List Nat} (h : ∀ d ∈ A, 0 < d) (n t : Nat) :
    (A.map (fun d => n/d)).sum + block n (hits A) t =
      (A.map (fun d => (n+t)/d)).sum := by
  induction t with
  | zero => simp [block]
  | succ t ih =>
    rw [block, ← Nat.add_assoc, ih]
    exact hits_pos h (n+t)

theorem floor_error {A : List Nat} (h : ∀ d ∈ A, 0 < d) (n t : Nat) :
    (A.map (fun d => n/d)).sum + (A.map (fun d => t/d)).sum ≤
      (A.map (fun d => (n+t)/d)).sum ∧
    (A.map (fun d => (n+t)/d)).sum ≤
      (A.map (fun d => n/d)).sum + (A.map (fun d => t/d)).sum + A.length := by
  induction A with
  | nil => simp
  | cons d A ih =>
    obtain ⟨hl, hu⟩ := ih (fun d hd => h d (by simp [hd]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_div (h d (by simp))]
    split <;> omega

theorem block_bounds {A : List Nat} (h : ∀ d ∈ A, 0 < d) (n t : Nat) :
    (A.map (fun d => t/d)).sum ≤ block n (hits A) t ∧
    block n (hits A) t ≤ (A.map (fun d => t/d)).sum + A.length := by
  have := sum_floors h n t
  obtain ⟨hl,hu⟩ := floor_error h n t
  omega

theorem positive_products {B : List Nat} (h : ∀ p ∈ B, 0 < p) (k : Nat) :
    ∀ d ∈ products B k, 0 < d := by
  induction B generalizing k with
  | nil => cases k <;> simp [products]
  | cons p B ih =>
    have hi := ih (fun q hq => h q (by simp [hq]))
    cases k with
    | zero => simp [products]
    | succ k =>
      intro d hd
      rw [products, List.mem_append, List.mem_map] at hd
      rcases hd with hd | ⟨d, hd, rfl⟩
      · exact hi _ _ hd
      · exact Nat.mul_pos (h p (by simp)) (hi _ _ hd)

/-- A shift-free lower estimate for the number of rows with exactly k hits. -/
theorem exact_sieve {B : List Nat} (h : B.Pairwise Nat.Coprime)
    (hp : ∀ p ∈ B, 0 < p) (n t k : Nat) :
    ((products B k).map (fun d => t/d)).sum ≤
      block n (fun m => if hits B m = k then 1 else 0) t +
      (k+1) * (((products B (k+1)).map (fun d => t/d)).sum +
        (products B (k+1)).length) := by
  have aux :
      block n (hits (products B k)) t ≤
        block n (fun m => if hits B m = k then 1 else 0) t +
        (k+1) * block n (hits (products B (k+1))) t := by
    induction t with
    | zero => simp [block]
    | succ t ih =>
      rw [block, block, block, Nat.mul_add, factorial_identity h, factorial_identity h]
      have := pointwise (hits B (n+t+1)) k
      omega
  have lo := (block_bounds (positive_products hp k) n t).1
  have hi := Nat.mul_le_mul_left (k+1) (block_bounds (positive_products hp (k+1)) n t).2
  omega

/-- Product of the moduli that divide m. For a bin of primes this is a
squarefree divisor of the smooth component. -/
def part (B : List Nat) (m : Nat) :=
  (B.filter (fun p => decide (p ∣ m))).prod

theorem part_cons (p m : Nat) (B : List Nat) :
    part (p::B) m = if p ∣ m then p * part B m else part B m := by
  by_cases hp : p ∣ m <;> simp [part, hp]

theorem power_le_part {B : List Nat} {L : Nat} (h : ∀ p ∈ B, L ≤ p) (m : Nat) :
    L ^ hits B m ≤ part B m := by
  induction B with
  | nil => simp [part, hits]
  | cons p B ih =>
    have hi := ih (fun q hq => h q (by simp [hq]))
    rw [part_cons, hits_cons]
    split
    · rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul (h p (by simp)) hi
    · exact hi

theorem coprime_part {B : List Nat} {p : Nat}
    (h : ∀ q ∈ B, Nat.Coprime p q) (m : Nat) :
    Nat.Coprime p (part B m) := by
  induction B with
  | nil => simp [part]
  | cons q B ih =>
    have hi := ih (fun q hq => h q (by simp [hq]))
    rw [part_cons]
    split
    · exact (h q (by simp)).mul_right hi
    · exact hi

/-- Any quantity divisible by all hit moduli is divisible by their product. -/
theorem part_dvd {B : List Nat} (h : B.Pairwise Nat.Coprime)
    {m s : Nat} (hd : ∀ p ∈ B, p ∣ m → p ∣ s) : part B m ∣ s := by
  induction B with
  | nil => simp [part]
  | cons p B ih =>
    rw [List.pairwise_cons] at h
    have hi := ih h.2 (fun q hq => hd q (by simp [hq]))
    rw [part_cons]
    split
    · rename_i hp
      exact (coprime_part h.1 m).mul_dvd_of_dvd_of_dvd (hd p (by simp) hp) hi
    · exact hi

/-- Finite sieve for large labels. For a bin of distinct primes below the
smoothness cutoff, take s m equal to the smooth component of m. The bound
on the two sums uses only t, k and B, uniformly over all offsets n. -/
theorem large_labels {B : List Nat} {L : Nat} (h : B.Pairwise Nat.Coprime)
    (hL : 0 < L) (hB : ∀ p ∈ B, L ≤ p)
    (s : Nat → Nat) (hs : ∀ m, 0 < m → 0 < s m)
    (hd : ∀ m, 0 < m → ∀ p ∈ B, p ∣ m → p ∣ s m)
    (n t k : Nat) :
    ((products B k).map (fun d => t/d)).sum ≤
      block n (fun m => if L^k ≤ s m then 1 else 0) t +
      (k+1) * (((products B (k+1)).map (fun d => t/d)).sum +
        (products B (k+1)).length) := by
  have aux :
      block n (fun m => if hits B m = k then 1 else 0) t ≤
      block n (fun m => if L^k ≤ s m then 1 else 0) t := by
    induction t with
    | zero => simp [block]
    | succ t ih =>
      rw [block, block]
      apply Nat.add_le_add ih
      have pos : 0 < n+t+1 := by omega
      have size := Nat.le_of_dvd (hs _ pos) (part_dvd h (hd _ pos))
      have hp := power_le_part hB (n+t+1)
      split
      · rename_i he
        rw [he] at hp
        rw [ite_eq_left (Nat.le_trans hp size)]
        exact Nat.le_refl _
      · omega
  exact Nat.le_trans (exact_sieve h (fun p hp => Nat.lt_of_lt_of_le hL (hB p hp)) n t k)
    (Nat.add_le_add_right aux _)

#print axioms pointwise
#print axioms factorial_identity
#print axioms sum_floors
#print axioms block_bounds
#print axioms exact_sieve
#print axioms power_le_part
#print axioms part_dvd
#print axioms large_labels

end Sieve461
