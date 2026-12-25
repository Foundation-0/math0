import Init

namespace Erasure
variable {A : List Nat} {D d m h t k q x p : Nat}

structure Block (A : List Nat) (D d : Nat) : Prop where
  nd : A.Nodup
  size : D < A.length
  zero : 0 ∈ A
  top : d ∈ A
  le : ∀ a ∈ A, a ≤ d
  dense : d < 2*D

theorem pack (B : Block A D d) (f : Nat → Nat) (L : Nat) (dl : d ≤ L)
    (out : ∀ a ∈ A, f a ≤ L ∧ f a ∉ A)
    (inj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → f a ≠ f b) : 2*D < L := by
  have N : (A ++ A.map f).Nodup := by
    refine List.nodup_append.mpr ⟨B.nd, List.pairwise_map.mpr
      (B.nd.imp_of_mem fun ha hb => inj _ ha _ hb), ?_⟩
    intro a ha b hb e
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact (out c hc).2 (e ▸ ha)
  have H := N.length_le_of_subset (l₂ := List.range (L+1)) (by
    intro a ha
    apply List.mem_range.mpr
    rcases List.mem_append.mp ha with u|u
    · have := B.le a u; omega
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp u
      exact Nat.lt_succ_of_le (out b hb).1)
  simp only [List.length_append, List.length_map, List.length_range] at H
  have := B.size; omega

def Miss (A : List Nat) (p : Nat) := ∀ a ∈ A, ∀ b ∈ A, a+b+1 ≠ p

theorem pair (B : Block A D d) (P : Miss A p) (X : Miss A (x+1))
    (hp : p ≤ d+1) (hx : d+p ≤ x+1) : 2*D+p < x := by
  let f := fun a => if a < p then p-1-a else if a = d ∧ x < d+p then d+1 else x-a
  have H := pack B f (if x < d+p then d+1 else x-p) (by split <;> omega) (by
    intro a ha
    have u := B.le a ha
    constructor
    · unfold f; repeat' first | omega | split
    · intro v
      have w := B.le _ v
      have g := P a ha _ v
      have j := X a ha _ v
      unfold f at *; repeat' first | omega | split at *) (by
    intro a ha b hb ne
    have u := B.le a ha
    have w := B.le b hb
    unfold f; repeat' first | omega | split)
  have := B.dense; split at H <;> omega

theorem small (B : Block A D d) (P : Miss A p) (hp : p ≤ 2*D) :
    2*D+p ≤ 2*d := by
  by_cases u : p ≤ d+1
  · have := pair (x := 2*d+1) B P (by
      intro a ha b hb; have := B.le a ha; have := B.le b hb; omega) u (by omega)
    omega
  · have := pair (p := 0) (x := p-1) B (by unfold Miss; omega)
      (by rwa [Nat.sub_add_cancel (by omega)]) (by omega) (by omega)
    omega

inductive Sum (A : List Nat) : Nat → Nat → Prop
  | nil : Sum A 0 0
  | step {k x a} : Sum A k x → a ∈ A → Sum A (k+1) (x+a)

theorem triple (B : Block A D d) (hp : p ≤ d) (lo : d+p ≤ x)
    (hi : x ≤ 2*d+p) (P : ∀ z, Sum A 3 z → z+1 ≠ p) (X : ¬Sum A 3 x) : False := by
  let v := fun a => if x ≤ 2*d+a then x-a else p-1-a
  let f := fun a => if v a ≤ d then v a else v a-d
  have M (a) (ha : a ∈ A) : Miss A (v a+1) := by
    intro b hb c hc e
    have s := ((Sum.nil.step hb).step hc).step ha
    have u := B.le a ha
    have w := P _ s
    apply X
    rwa [show x = 0+b+c+a by unfold v at e; split at e <;> omega]
  have V (a) (ha : a ∈ A) : v a ≤ 2*d := by unfold v; split <;> omega
  have H := pack B f d (Nat.le_refl _) (by
    intro a ha
    have := V a ha
    constructor
    · unfold f; split <;> omega
    · intro h
      have u := M a ha _ h _ B.zero
      have w := M a ha _ h _ B.top
      unfold f at *; repeat' first | omega | split at *) (by
    intro a ha b hb ne e
    have u := B.le a ha
    have w := B.le b hb
    have i : v a ≠ v b := by unfold v; repeat' first | omega | split
    have j := V a ha
    have l := V b hb
    have h := B.dense
    unfold f at e
    by_cases r : v a ≤ d
    · have := pair B (M a ha) (M b hb)
      repeat' first | omega | split at e
    · have := pair B (M b hb) (M a ha)
      repeat' first | omega | split at e)
  exact Nat.lt_asymm H B.dense

theorem pad {i} (a : 0 ∈ A) (s : Sum A i x) (h : i ≤ k) : Sum A k x := by
  induction h with
  | refl => exact s
  | step _ ih => exact ih.step a

theorem cover (B : Block A D d) (i : Nat) (hp : p ≤ 2*D)
    (lo : d+p ≤ x ∨ (p = 0 ∧ 2*d ≤ x+2*D))
    (hi : x ≤ i*(D+(p+1)/2)+2*D+p) (P : ∀ z, Sum A (i+2) z → z+1 ≠ p) :
    Sum A (i+2) x := by
  induction i generalizing x
  all_goals
    apply Classical.byContradiction
    intro X
    have U : Miss A p := by
      intro a ha b hb
      have := P _ (pad B.zero ((Sum.nil.step ha).step hb) (by omega))
      omega
    have V : Miss A (x+1) := by
      intro a ha b hb e
      apply X
      rw [show x = 0+a+b by omega]
      exact pad B.zero ((Sum.nil.step ha).step hb) (by omega)
    have u := small B U hp
    have v := B.dense
    have w := pair B U V (by omega)
    by_cases e : x ≤ 2*D+p
    · have := small B V
      omega
  · simp at hi; omega
  · rename_i j ih
    by_cases b : x ≤ 2*d+p
    · exact triple B (by omega) (by omega) b
        (fun z s => P z (pad B.zero s (by omega))) (fun s => X (pad B.zero s (by omega)))
    rw [Nat.succ_mul] at hi
    have s := ih (x := x-d) (by omega) (by omega) (fun z h => P z (h.step B.zero))
    apply X
    simpa [Nat.sub_add_cancel (show d ≤ x by omega)] using s.step B.top

def Pay (A : List Nat) (m h n : Nat) :=
  ∃ i s l, Sum A i s ∧ i*h ≤ l ∧ n = l*m+s

def Good (A : List Nat) (D t : Nat) :=
  A.Nodup ∧ 0 ∈ A ∧ D < A.length ∧ ∀ a ∈ A, a ≤ D+t

def Last (D m k t q : Nat) :=
  q ≤ t ∧ (k+1)*(D+q)+1 < m+2*q ∧
  ∀ u, q < u → u ≤ t → m+2*u ≤ (k+1)*(D+u)+1

theorem upper (ht : t < D) (hm : D+t < m) (hh : 0 < h)
    (R : m ≤ (k+2)*D+1) (Q : Last D m k t q) (G : Good A D t)
    (n : Nat) (hn : (k+2)*h*m+2*q ≤ n) : Pay A m h n := by
  obtain ⟨nd,z,sz,bd⟩ := G
  have ne : A ≠ [] := by intro e; simp [e] at z
  let d := A.max ne
  have top : d ∈ A := List.max_mem ne
  have db := bd d top
  have B : Block A D d := ⟨nd,sz,z,top,(List.max_le_iff ne).mp (Nat.le_refl _),by omega⟩
  let r := n % m
  let l := n / m
  have rm : r < m := Nat.mod_lt n (by omega)
  have e : n = l*m+r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod n m).symm
  have L : (k+2)*h ≤ l := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases a : 2*t ≤ r
  · refine ⟨_,_,_,cover (p := 0) (x := r) B k (by omega) (by omega) ?_ (by intros; omega),L,e⟩
    simp [Nat.add_mul] at R ⊢; omega
  have via (i : Nat) (il : (i+2)*h < l) (cap : m ≤ i*(D+(r+1+1)/2)+2*D+1) :
      Pay A m h n := by
    apply Classical.byContradiction
    intro H
    have s := cover (p := r+1) (x := m+r) B i (by omega) (by omega) (by omega) (by
      intro y hy ey
      exact H ⟨_,_,l,hy,by omega,by rw [show y = r by omega]; exact e⟩)
    refine H ⟨_,_,l-1,s,by omega,?_⟩
    rw [Nat.sub_mul, Nat.one_mul]
    have := Nat.mul_le_mul_right m (show 1 ≤ l by omega)
    omega
  by_cases b : r < 2*q
  · apply via k
    · have : (k+2)*h ≠ l := by intro u; rw [u] at hn; omega
      omega
    · rw [Nat.add_mul] at R
      have := Nat.mul_le_mul_left k (Nat.le_add_right D ((r+1+1)/2))
      omega
  have W := Q.2.2 ((r+1+1)/2) (by omega) (by omega)
  cases k with
  | zero => simp at W; omega
  | succ j =>
    apply via j
    · rw [Nat.succ_add, Nat.succ_mul] at L; omega
    · rw [Nat.add_mul j.succ, Nat.succ_mul j] at W; omega

def worst (D q : Nat) :=
  0 :: (List.range' q (q-1) ++ List.range' (max 1 (2*q)) (D-(q-1)))

theorem sharp (ht : t < D) (hm : D+t < m) (hh : 0 < h)
    (R : m ≤ (k+2)*D+1) (Q : Last D m k t q) :
    (∀ A, Good A D t → ∀ n, (k+2)*h*m+2*q ≤ n → Pay A m h n) ∧
    Good (worst D q) D t ∧ ¬Pay (worst D q) m h ((k+2)*h*m+2*q-1) := by
  have qt := Q.1
  refine ⟨fun _ => upper ht hm hh R Q, ?_, ?_⟩
  · simp only [Good, worst, List.nodup_cons, List.nodup_append, List.nodup_range' 1,
      List.mem_append, List.mem_range'_1, List.mem_cons, List.length_cons,
      List.length_append, List.length_range']
    repeat' first | omega | constructor! | intro
  have bounds {i s} (u : Sum (worst D q) i s) :
      s ≤ i*(D+q) ∧ s+1 ≠ 2*q ∧ (s = 0 ∨ q ≤ s) := by
    induction u with
    | nil => simp; omega
    | step u a ih =>
      simp only [worst, List.mem_cons, List.mem_append, List.mem_range'_1] at a
      rw [Nat.succ_mul]; omega
  rintro ⟨i,s,l,u,il,e⟩
  obtain ⟨cap,gap,_⟩ := bounds u
  have pos := Nat.mul_le_mul (show 1 ≤ (k+2)*h from
    Nat.mul_pos (by omega) hh) (show 1 ≤ m by omega)
  have lt : l < (k+2)*h := by
    by_cases a : l = (k+2)*h
    · rw [a] at e; omega
    apply Nat.lt_of_not_ge
    intro w
    have b := Nat.mul_le_mul_right m (show (k+2)*h+1 ≤ l by omega)
    rw [Nat.succ_mul] at b; omega
  have lo := Nat.mul_le_mul_right m (show l+1 ≤ (k+2)*h by omega)
  rw [Nat.succ_mul] at lo
  have hi := Nat.mul_le_mul_right (D+q) (show i ≤ k+1 by
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt il lt)))
  have := Q.2.1
  omega

theorem threshold (ht : 0 < t) (hd : t < D) (hm : D+t < m) (hh : 0 < h) :
    let k := (m-2)/D-1
    let q := if k ≤ 1 then t else min t (((m-2)%D)/(k-1))
    let C := (k+2)*h*m+2*q
    (∀ A, Good A D t → ∀ n, C ≤ n → Pay A m h n) ∧
    Good (worst D q) D t ∧ ¬Pay (worst D q) m h (C-1) := by
  intro k q C
  have u : 1 ≤ (m-2)/D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have e := Nat.div_add_mod (m-2) D
  rw [Nat.mul_comm, show (m-2)/D = k+1 by unfold k; omega] at e
  have r := Nat.mod_lt (m-2) (show 0 < D by omega)
  apply sharp hd hm hh
  · rw [Nat.succ_mul (k+1)]; omega
  have key (a : Nat) : (k+1)*(D+a)+1 < m+2*a ↔ k ≤ 1 ∨ a ≤ (m-2)%D/(k-1) := by
    rw [Nat.mul_add, Nat.succ_mul k a]
    by_cases b : k ≤ 1
    · have := Nat.mul_le_mul_right a b; omega
    · rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm a, Nat.sub_mul k 1 a]
      omega
  refine ⟨by unfold q; split <;> omega, (key q).mpr (by unfold q; split <;> omega), ?_⟩
  intro a ha bound
  have := key a
  unfold q at ha; split at ha <;> omega

#print axioms threshold
end Erasure
