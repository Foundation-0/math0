/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace DazePiWall

/-- Positive start positions 1 through n (the one-based convention). -/
def starts (n : Nat) : List Nat := List.range' 1 n

private theorem mem_starts {n j : Nat} : j ∈ starts n ↔ 1 ≤ j ∧ j ≤ n := by
  rw [starts, List.mem_range'_1, Nat.add_comm 1 n, Nat.lt_succ_iff]

private theorem range_nodup (s n : Nat) : (List.range' s n).Nodup := by
  induction n generalizing s with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range'_succ, List.nodup_cons]
    refine ⟨?_, ih (s+1)⟩
    rw [List.mem_range'_1]
    omega

private theorem starts_nodup (n : Nat) : (starts n).Nodup :=
  range_nodup 1 n

/-- Euler's totient, by counting the positive coprime residue representatives. -/
def totient (n : Nat) : Nat := (starts n).countP (fun j => Nat.gcd j n == 1)

/-- The one-domino tiling of total size n+1 with start j. -/
def oneDominoWord (n j : Nat) : List Nat :=
  List.replicate (j - 1) 1 ++ [2] ++ List.replicate (n - j) 1

/-- All admissible starts, with the coprime filter explicitly imposed. -/
def primitiveStarts (n : Nat) : List Nat :=
  (starts n).filter (fun j => Nat.gcd j n == 1)

/-- The marked words for those starts. -/
def markedDominoWords (n : Nat) : List (List Nat) :=
  (primitiveStarts n).map (oneDominoWord n)

private theorem mem_primitiveStarts {n j : Nat} :
    j ∈ primitiveStarts n ↔ (1 ≤ j ∧ j ≤ n) ∧ Nat.gcd j n = 1 := by
  rw [primitiveStarts, List.mem_filter, mem_starts]
  exact ⟨fun ⟨hj, hg⟩ => ⟨hj, Nat.beq_eq.mp hg⟩,
    fun ⟨hj, hg⟩ => ⟨hj, Nat.beq_eq.mpr hg⟩⟩

/-- Each start yields a tiling of the required total size with one domino. -/
theorem oneDominoWord_valid (n j : Nat) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (oneDominoWord n j).sum = n + 1 ∧
    (oneDominoWord n j).count 2 = 1 ∧
    (oneDominoWord n j).takeWhile (· == 1) = List.replicate (j - 1) 1 := by
  unfold oneDominoWord
  constructor
  · simp only [List.sum_append, List.sum_replicate_nat, Nat.mul_one, List.sum_singleton]
    omega
  constructor
  · have countRep (k : Nat) : (List.replicate k 1).count 2 = 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.count_cons]
        exact ih
    rw [List.count_append, List.count_append, countRep, countRep]
    rfl
  · induction (j - 1) with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, List.cons_append, List.takeWhile_cons]
      change 1 :: _ = 1 :: _
      rw [ih]

/-- Distinct admissible starts are distinct marked words. -/
theorem markedDominoWords_nodup (n : Nat) : (markedDominoWords n).Nodup := by
  unfold markedDominoWords
  change List.Pairwise (· ≠ ·) ((primitiveStarts n).map (oneDominoWord n))
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ ((starts_nodup n).filter _ : (primitiveStarts n).Nodup)
  intro j k hj hk hne heq
  obtain ⟨⟨hjpos, hjle⟩, _⟩ := mem_primitiveStarts.mp hj
  obtain ⟨⟨hkpos, hkle⟩, _⟩ := mem_primitiveStarts.mp hk
  have h := congrArg (fun w : List Nat => (w.takeWhile (· == 1)).length) heq
  rw [(oneDominoWord_valid n j hjpos hjle).2.2,
    (oneDominoWord_valid n k hkpos hkle).2.2, List.length_replicate,
    List.length_replicate] at h
  exact hne (by omega)

/-- Marked coprime starts counted as actual words give Euler's totient. -/
theorem markedDomino_eq_totient (n : Nat) (_hn : 1 ≤ n) :
    (markedDominoWords n).length = totient n := by
  simp [markedDominoWords, primitiveStarts, totient, List.countP_eq_length_filter]

/-- Divisors in the usual positive range. -/
def divisors (n : Nat) : List Nat := (starts n).filter (fun d => decide (d ∣ n))

private theorem mem_divisors {n d : Nat} :
    d ∈ divisors n ↔ (1 ≤ d ∧ d ≤ n) ∧ d ∣ n := by
  simp [divisors, mem_starts]

private theorem divisors_nodup (n : Nat) : (divisors n).Nodup :=
  (starts_nodup n).filter _

/-- The class of starts with reduced denominator d. Scale coprime
representatives modulo d by n/d. -/
private def scaledStarts (n d : Nat) : List Nat :=
  (primitiveStarts d).map (fun j => (n / d) * j)

private theorem scale_pos {n d : Nat} (hn : 0 < n) (hd : d ∣ n) :
    0 < n / d := by
  have h := Nat.div_mul_cancel hd
  exact Nat.pos_of_ne_zero (by intro hz; rw [hz, Nat.zero_mul] at h; omega)

private theorem scaled_spec {n d x : Nat} (hn : 0 < n) (hd : d ∣ n)
    (hx : x ∈ scaledStarts n d) :
    x ∈ starts n ∧ Nat.gcd x n = n / d := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨hjpos, hjle⟩, hg⟩ := mem_primitiveStarts.mp hj
  have hp := scale_pos hn hd
  have hmul := Nat.div_mul_cancel hd
  constructor
  · apply mem_starts.mpr
    exact ⟨Nat.mul_pos hp hjpos, (by have hh := Nat.mul_le_mul_left (n / d) hjle; rwa [hmul] at hh)⟩
  · calc
      Nat.gcd ((n / d) * j) n =
          Nat.gcd ((n / d) * j) ((n / d) * d) := congrArg (Nat.gcd ((n / d) * j)) hmul.symm
      _ = n / d := by rw [Nat.gcd_mul_left, hg, Nat.mul_one]

private theorem reduced_repr {n x : Nat} (hn : 0 < n) (hx : x ∈ starts n) :
    ∃ d ∈ divisors n, x ∈ scaledStarts n d := by
  let g := Nat.gcd x n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
  have hgn : g ∣ n := Nat.gcd_dvd_right x n
  have hgx : g ∣ x := Nat.gcd_dvd_left x n
  have hgn' := Nat.mul_div_cancel' hgn
  have hgx' := Nat.mul_div_cancel' hgx
  let d := n / g
  have hd : d ∣ n := Nat.div_dvd_of_dvd hgn
  have hdp : 0 < d := scale_pos hn hgn
  have hs : n / d = g := by
    exact Nat.eq_of_mul_eq_mul_right hdp ((Nat.div_mul_cancel hd).trans hgn'.symm)
  obtain ⟨hxp, hxn⟩ := mem_starts.mp hx
  have hj : x / g ∈ primitiveStarts d := by
    apply mem_primitiveStarts.mpr
    refine ⟨⟨scale_pos hxp hgx, ?_⟩, ?_⟩
    · apply Nat.le_of_mul_le_mul_left _ hg
      rw [hgx', hgn']
      exact hxn
    · rw [Nat.gcd_div hgx hgn, Nat.div_self hg]
  refine ⟨d, mem_divisors.mpr ⟨⟨hdp, Nat.le_of_dvd hn hd⟩, hd⟩, ?_⟩
  apply List.mem_map.mpr
  exact ⟨x / g, hj, by rw [hs, hgx']⟩

private theorem scaled_nodup {n d : Nat} (hn : 0 < n) (hd : d ∣ n) :
    (scaledStarts n d).Nodup := by
  apply List.Pairwise.map (R := (· ≠ ·))
  · intro x y hne heq
    exact hne (Nat.eq_of_mul_eq_mul_left (scale_pos hn hd) heq)
  · exact (starts_nodup d).filter _

private theorem scaled_disjoint {n d e x : Nat} (hn : 0 < n)
    (hd : d ∈ divisors n) (he : e ∈ divisors n)
    (hx : x ∈ scaledStarts n d) (hy : x ∈ scaledStarts n e) :
    d = e := by
  have hd' := (mem_divisors.mp hd).2
  have he' := (mem_divisors.mp he).2
  have h := (scaled_spec hn hd' hx).2.symm.trans (scaled_spec hn he' hy).2
  apply Nat.eq_of_mul_eq_mul_left (scale_pos hn hd')
  rw [Nat.div_mul_cancel hd', h, Nat.div_mul_cancel he']

private theorem scaled_length (n : Nat) (ds : List Nat) :
    (ds.flatMap (scaledStarts n)).length = (ds.map totient).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [scaledStarts, primitiveStarts, totient, List.countP_eq_length_filter, ← ih]

private theorem listSplit (a : Nat) (r : List Nat) (h : a ∈ r) :
    ∃ pre post, r = pre ++ a :: post := by
  induction r with
  | nil => cases h
  | cons b r ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst b
      exact ⟨[], r, rfl⟩
    · obtain ⟨pre, post, hr⟩ := ih ht
      exact ⟨b :: pre, post, congrArg (List.cons b) hr⟩

private theorem permExt (l r : List Nat) (hl : l.Nodup) (hr : r.Nodup)
    (h : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact .nil
    | cons a r =>
      have hf := (h a).mpr List.mem_cons_self
      cases hf
  | cons a l ih =>
    obtain ⟨pre, post, rfl⟩ := listSplit a r ((h a).mp List.mem_cons_self)
    have hp : (pre ++ a :: post).Perm (a :: pre ++ post) := List.perm_middle
    have hl' := List.nodup_cons.mp hl
    have hr' := List.nodup_cons.mp (hp.nodup hr)
    have hm : ∀ x, x ∈ l ↔ x ∈ pre ++ post := by
      intro x
      have h' := (h x).trans hp.mem_iff
      constructor
      · intro hx
        have he := h'.mp (List.mem_cons_of_mem a hx)
        exact (List.mem_cons.mp he).resolve_left (fun e => hl'.1 (e ▸ hx))
      · intro hx
        have he := h'.mpr (List.mem_cons_of_mem a hx)
        exact (List.mem_cons.mp he).resolve_left (fun e => hr'.1 (e ▸ hx))
    exact (List.Perm.cons a (ih _ hl'.2 hr'.2 hm)).trans hp.symm

/-- The positive integers up to n are partitioned by their reduced
denominator d dividing n. This is the exact convolution 1 * φ = id. -/
theorem sum_totient_divisors (n : Nat) (hn : 1 ≤ n) :
    ((divisors n).map totient).sum = n := by
  let classes := (divisors n).flatMap (scaledStarts n)
  have nodup : classes.Nodup := by
    change List.Pairwise (· ≠ ·) ((divisors n).flatMap (scaledStarts n))
    rw [List.pairwise_flatMap]
    constructor
    · intro d hd
      exact scaled_nodup hn (mem_divisors.mp hd).2
    · apply List.Pairwise.imp_of_mem _ (divisors_nodup n)
      intro d e hd he hne x hx y hy hxy
      subst y
      exact hne (scaled_disjoint hn hd he hx hy)
  have perm : classes.Perm (starts n) := by
    apply permExt _ _ nodup (starts_nodup n)
    intro x
    change x ∈ (divisors n).flatMap (scaledStarts n) ↔ x ∈ starts n
    rw [List.mem_flatMap]
    exact ⟨fun ⟨d, hd, hx⟩ => (scaled_spec hn (mem_divisors.mp hd).2 hx).1,
      reduced_repr hn⟩
  have h := perm.length_eq
  change ((divisors n).flatMap (scaledStarts n)).length = (starts n).length at h
  rw [scaled_length] at h
  simpa [starts] using h

end DazePiWall
