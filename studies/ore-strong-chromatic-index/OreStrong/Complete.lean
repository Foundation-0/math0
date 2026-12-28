import OreStrong.Graphs

/-!
# `χ'_s(K_{p,q}) = pq` for all `p, q`

Any two edges of `K_{p,q}` conflict, so a strong colouring is injective on edges.
-/

namespace OreStrong

theorem nth_mem : ∀ (E : List Edge) (i : Nat), i < E.length → nth E i ∈ E
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.mem_cons_self ..
  | _ :: l, i + 1, h => List.mem_cons_of_mem _ (nth_mem l i (Nat.lt_of_succ_lt_succ h))

theorem sum_const_range (q : Nat) : ∀ p, ((List.range p).map (fun _ => q)).sum = p * q
  | 0 => by simp
  | p + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_const_range q p, Nat.succ_mul]
    simp

theorem complete_length (p q : Nat) : (complete p q).length = p * q := by
  unfold complete
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  exact sum_const_range q p

theorem mem_complete {p q : Nat} {e : Edge} :
    e ∈ complete p q ↔ ∃ x y, x < p ∧ y < q ∧ e = (x, p + y) := by
  unfold complete
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    exact ⟨x, y, List.mem_range.mp hx, List.mem_range.mp hy, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, List.mem_range.mpr hx, List.mem_map.mpr ⟨y, List.mem_range.mpr hy, rfl⟩⟩

theorem complete_noTwoFree (p q : Nat) : NoTwoFree (complete p q) := by
  intro a b hab hb
  obtain ⟨x, y, hx, hy, he⟩ := mem_complete.mp (nth_mem _ a (Nat.lt_trans hab hb))
  obtain ⟨x', y', hx', hy', hf⟩ := mem_complete.mp (nth_mem _ b hb)
  have hadj : adjB (complete p q) x (p + y') = true := by
    unfold adjB
    rw [List.any_eq_true]
    exact ⟨(x, p + y'), mem_complete.mpr ⟨x, y', hx, hy', rfl⟩, by simp⟩
  rw [he, hf]
  simp [conflictB, hadj]

/-- Sharpness of Conjecture 1.1: `χ'_s(K_{p,q}) = pq` for all `p` and `q`. -/
theorem complete_exact (p q k : Nat) : StrongColorable (complete p q) k ↔ p * q ≤ k := by
  constructor
  · intro h
    have := length_le_of_noTwoFree (complete_noTwoFree p q) h
    rwa [complete_length] at this
  · intro h
    have := colorable_length (complete p q)
    rw [complete_length] at this
    exact this.mono h

/-- If `E` has a checked strong `k`-colouring, `|E| = 2k`, and no three edges are pairwise
non-conflicting, then `χ'_s(E) = k` exactly. -/
theorem exact_of_checks (E : List Edge) (k : Nat) (col : List Nat)
    (hcol : checkColoring E k col = true) (h3 : noThreeFreeB E = true)
    (hlen : E.length = 2 * k) : ∀ l, StrongColorable E l ↔ k ≤ l := by
  intro l
  constructor
  · intro h
    have := length_le_of_noThreeFree (noThreeFree_of_check E h3) h
    rw [hlen] at this
    exact Nat.le_of_mul_le_mul_left this (by decide)
  · intro h
    exact (colorable_of_check E k col hcol).mono h

end OreStrong
