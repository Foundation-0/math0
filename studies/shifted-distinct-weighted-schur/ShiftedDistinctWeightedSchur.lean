import Init

/-!
# Exact Shifted Distinct Weighted Schur Thresholds (`x + k*y = z`)

For integers `k ≥ 1` and `s ≥ 1`, let `D_k(s)` be the least integer `N` such that
every 2-colouring of `[s, N]` contains pairwise distinct monochromatic integers
`x, y, z ∈ [s, N]` satisfying `x + k*y = z`.

Main results (Pure-`Init` Lean 4.36.0):
- `sharp`: for all `k ≥ 2`, `s ≥ 1`, `D_k(s) = (k^2 + 3*k + 1)*s + k + 2`.
- `sharp_k1_ge2`: for `k = 1`, `s ≥ 2`, `D_1(s) = 5*s + 3 = (1^2 + 3*1 + 1)*s + 1 + 2`.
- `sharp_k1_s1`: for `k = 1`, `s = 1`, `D_1(1) = 9` (the unique sporadic exception).
- `complete_threshold`: unified exact theorem for all `k ≥ 1`, `s ≥ 1`.
- `nonunique_s1_ge3`: for all `k ≥ 3` and `s = 1`, at `N = D_k(1) - 1` there exist at
  least two genuinely distinct avoiding 2-colourings (normalised at `1`), obtained by
  flipping `2*k + 2 = 2 + k*2`, which is protected purely by distinctness `x ≠ y`.
-/

def Hit (k s n : Nat) (f : Nat → Bool) : Prop :=
  ∃ x y, s ≤ x ∧ s ≤ y ∧ x ≠ y ∧ x < x + k * y ∧ y < x + k * y ∧
    x + k * y ≤ n ∧ f x = f y ∧ f (x + k * y) = f x

def top (k s : Nat) : Nat := s + k * s + k * s + k * s + k * (k * s) + k + 2

def threshold (k s : Nat) : Nat :=
  if k = 1 ∧ s = 1 then 9 else top k s

theorem top_eq_poly (k s : Nat) : top k s = (k * k + 3 * k + 1) * s + k + 2 := by
  unfold top
  have h1 : (k * k + 3 * k + 1) * s = k * k * s + 3 * k * s + s := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have h2 : 3 * k * s = k * s + k * s + k * s := by
    simp only [show (3 : Nat) = 1 + 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  rw [h1, h2, Nat.mul_assoc]
  omega

theorem top_s1_factored (k : Nat) : top k 1 = (k + 1) * (k + 3) := by
  rw [top_eq_poly, Nat.mul_one, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

section GeneralKGe2

variable {k s n : Nat} {f : Nat → Bool}

theorem two {a b c : Bool} (h : a ≠ b) (g : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem step (K : 2 ≤ k) (S : 1 ≤ s) (H : ¬Hit k s n f)
    (x y : Nat) (a : s ≤ x) (b : s ≤ y) (e : x ≠ y)
    (u : x + k * y ≤ n) (h : f x = f y) : f (x + k * y) ≠ f x := by
  have := Nat.le_mul_of_pos_left y (show 0 < k by omega)
  exact fun g => H ⟨x, y, a, b, e, by omega, by omega, u, h, g⟩

macro "edge " F:term:max x:term:max y:term:max : term =>
  `($F $x $y (by omega) (by omega) (by omega) (by omega))

theorem small (K : 2 ≤ k) (S : 1 ≤ s) (H : ¬Hit k s (top k s) f)
    (b : Nat) (B : s < b) (U : b ≤ s + s) : f b = f s := by
  have F := step K S H
  by_cases bad : f b = f s
  · exact bad
  exfalso
  have pick (x : Nat) : f x = f s ∨ f x = f b := by
    by_cases e : f x = f s
    · exact .inl e
    · exact .inr (two e bad)
  have far (d : Nat) (D : s < d ∧ d ≠ b ∧ d ≠ s + b) (L : d + k * s + k * b ≤ top k s) :
      f d ≠ f (s + b) := by
    have := Nat.mul_le_mul_right s K
    have ab := Nat.mul_add k s b
    intro g
    have r := (edge F d (s + b)) g
    rw [Nat.mul_add, ← Nat.add_assoc] at r
    rcases pick d with h | h
    · have v := (edge F d s) h
      have w := (edge F (d + k * s) b) (two v (by rw [h]; exact bad))
      exact v (two (Ne.symm w) (Ne.symm r))
    · have v := (edge F d b) h
      have w := (edge F (d + k * b) s) (two v (by rw [h]; exact Ne.symm bad))
      rw [Nat.add_right_comm d] at r
      exact v (two (Ne.symm w) (Ne.symm r))
  have A := Nat.mul_le_mul_left k U
  rw [Nat.mul_add] at A
  have C := Nat.mul_le_mul_right s K
  have E := Nat.mul_le_mul_right (k * s) K
  have P := Nat.le_mul_of_pos_right k S
  let d := if b ≠ s + 1 then s + 1 else if s = 1 then 4 else s + 2
  have D : s < d ∧ d ≠ b ∧ d ≠ s + b ∧ d ≤ s + 3 := by
    unfold d
    split <;> try split
    all_goals omega
  have L : d + k * b + k * s + k * b ≤ top k s := by unfold top; omega
  have M := Nat.mul_le_mul_left k (Nat.le_of_lt B)
  have v := far d (by omega) (by omega)
  rcases pick d with h | h
  · exact (edge F d s) h (two (far (d + k * s) (by omega) (by omega)) v)
  · exact (edge F d b) h (two (far (d + k * b) (by omega) L) v)

theorem upper (K : 2 ≤ k) (S : 1 ≤ s) (f : Nat → Bool) :
    Hit k s (top k s) f := by
  apply Classical.byContradiction
  intro H
  have F := step K S H
  have G := small K S H
  have a := G (s + 1) (by omega) (by omega)
  have c := G (s + s) (by omega) (by omega)
  let p := s + 1 + k * s
  let q := s + 2 + k * s - k
  have A := Nat.le_mul_of_pos_right k S
  have B := Nat.mul_le_mul_right s K
  have C := Nat.mul_le_mul_right (k * s) K
  have P : k * p = k * s + k + k * (k * s) := by
    simp [p, Nat.mul_add]
  have T : k * (s + s) = k * s + k * s := Nat.mul_add ..
  have Q : k * q + k * k = k * s + (k + k) + k * (k * s) := by
    rw [← Nat.mul_add, show q + k = s + 2 + k * s by unfold q; omega]
    simp [Nat.mul_add, Nat.mul_two]
  have D := Nat.mul_le_mul_left k K
  have L : top k s = s + k * s + k * s + k * s + k * (k * s) + k + 2 := rfl
  have pp : p = s + 1 + k * s := rfl
  have qq : q + k = s + 2 + k * s := by unfold q; omega
  have st : k * (s + 1) = k * s + k := by simp [Nat.mul_add]
  have u : f p ≠ f s := by
    rw [← a]
    exact (edge F (s + 1) s) a
  have r : f q = f s := by
    by_cases h : f q = f s
    · exact h
    exfalso
    have j := (edge F p q) (two u h)
    have i := two j (Ne.symm u)
    have w : f (p + k * s) ≠ f s := by
      intro e
      by_cases X : s = 1
      · have W := (edge F (p + k * s) (s + s)) (e.trans c.symm)
        have eq : q = s + s + s := by unfold q; rw [X, Nat.mul_one]; omega
        rw [show p + k * s + k * (s + s) = p + k * q by rw [eq, Nat.mul_add k (s + s)]; omega] at W
        exact W (i.trans e.symm)
      · have W := (edge F (s + 1) (s + s)) (a.trans c.symm)
        rw [show s + 1 + k * (s + s) = p + k * s by unfold p; omega] at W
        exact W (e.trans a.symm)
    have l := (edge F (p + k * s) q) (two w h)
    have R := (edge F (p + k * q) s) i
    rw [Nat.add_right_comm p] at R
    exact R ((two l (Ne.symm w)).trans i.symm)
  have b : f (s + 2) = f s := by
    by_cases X : s = 1
    · rw [show s + 2 = q by unfold q; rw [X, Nat.mul_one]; omega]
      exact r
    · exact G _ (by omega) (by omega)
  have v := (edge F (s + 2) s) b
  rw [b] at v
  have z := (edge F q (s + 1)) (r.trans a.symm)
  rw [r, show q + k * (s + 1) = s + 2 + k * s + k * s by
    rw [Nat.mul_add, Nat.mul_one]; unfold q; omega] at z
  have m := (edge F (s + 2 + k * s) p) (two v u)
  have t := (edge F (s + 2 + k * s + k * s) p) (two z u)
  have i := two m (Ne.symm v)
  have o := two t (Ne.symm z)
  have R := (edge F (s + 2 + k * s + k * p) s) i
  rw [Nat.add_right_comm (s + 2 + k * s)] at R
  exact R (o.trans i.symm)

end GeneralKGe2

/-- The canonical 2-interval avoiding colouring on `[s, top k s - 1]` works for all `k ≥ 1, s ≥ 1`. -/
theorem lower_ge1 (k s : Nat) (K : 1 ≤ k) (S : 1 ≤ s) :
    ∃ f, ¬Hit k s (top k s - 1) f := by
  let p := s + 1 + k * s
  let m := s + 2 + k * s + k * p
  refine ⟨fun x => decide (p ≤ x ∧ x < m), ?_⟩
  rintro ⟨x, y, X, Y, E, _, _, L, h, g⟩
  simp only [decide_eq_decide] at h g
  by_cases hk : k = 1
  · subst hk
    simp only [p, m, top, Nat.one_mul] at L h g
    omega
  · have K2 : 2 ≤ k := by omega
    have P : k * p = k * s + k + k * (k * s) := by simp [p, Nat.mul_add]
    have N : top k s = m + k * s := by unfold top m; omega
    have D : p = s + 1 + k * s := rfl
    have M : m = s + 2 + k * s + k * p := rfl
    have A := Nat.mul_le_mul_left k Y
    have B := Nat.mul_le_mul_right s K2
    have C := Nat.mul_le_mul_right y K2
    have I : s < y → k * s + k ≤ k * y := by
      intro e
      simpa [Nat.mul_add] using Nat.mul_le_mul_left k e
    have J : p < y → k * p + k ≤ k * y := by
      intro e
      simpa [Nat.mul_add] using Nat.mul_le_mul_left k e
    have O : y < p → k * y ≤ k * p := fun e => Nat.mul_le_mul_left k (Nat.le_of_lt e)
    have YP : p ≤ y → k * p ≤ k * y := Nat.mul_le_mul_left k
    omega

theorem sharp (k s : Nat) (K : 2 ≤ k) (S : 1 ≤ s) :
    (∀ f, Hit k s (top k s) f) ∧ ∃ f, ¬Hit k s (top k s - 1) f :=
  ⟨upper K S, lower_ge1 k s (by omega) S⟩

section CaseKEq1

private def hasMono (edges : List (Nat × Nat × Nat)) (c : List Bool) : Bool :=
  edges.any fun (a, b, d) =>
    let ca := c.getD a false
    let cb := c.getD b false
    let cd := c.getD d false
    ca == cb && cd == ca

private def allFail (edges : List (Nat × Nat × Nat)) : Nat → List Bool → Bool
  | 0, acc => hasMono edges acc
  | n + 1, acc => allFail edges n (false :: acc) && allFail edges n (true :: acc)

private theorem allFail_sound_rev (edges : List (Nat × Nat × Nat)) :
    ∀ m acc, allFail edges m acc = true →
      ∀ r : List Bool, r.length = m → hasMono edges (r.reverse ++ acc) = true
  | 0, acc, h, [], _ => by simpa [allFail] using h
  | 0, _, _, _ :: _, hr => by simp at hr
  | m + 1, _, _, [], hr => by simp at hr
  | m + 1, acc, h, hd :: tl, hr => by
    simp only [allFail, Bool.and_eq_true] at h
    have htl : tl.length = m := by simpa using hr
    cases hd
    · simpa [List.reverse_cons, List.append_assoc] using
        allFail_sound_rev edges m (false :: acc) h.1 tl htl
    · simpa [List.reverse_cons, List.append_assoc] using
        allFail_sound_rev edges m (true :: acc) h.2 tl htl

private theorem allFail_sound (edges : List (Nat × Nat × Nat)) (n : Nat)
    (h : allFail edges n [] = true) (l : List Bool) (hl : l.length = n) :
    hasMono edges l = true := by
  have hr := allFail_sound_rev edges n [] h l.reverse (by simpa using hl)
  simpa [List.reverse_reverse] using hr

private theorem hasMono_exists (edges : List (Nat × Nat × Nat)) (c : List Bool)
    (h : hasMono edges c = true) :
    ∃ e ∈ edges, c.getD e.1 false = c.getD e.2.1 false ∧
      c.getD e.2.2 false = c.getD e.1 false := by
  unfold hasMono at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨a, b, d⟩, hmem, hbool⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hbool
  exact ⟨(a, b, d), hmem, hbool.1, hbool.2⟩

private def edgesK1S1 : List (Nat × Nat × Nat) :=
  [(0,1,2),(0,2,3),(0,3,4),(0,4,5),(0,5,6),(0,6,7),(0,7,8),
   (1,2,4),(1,3,5),(1,4,6),(1,5,7),(1,6,8),(2,3,6),(2,4,7),(2,5,8),(3,4,8)]

private def edgesK1S2 : List (Nat × Nat × Nat) :=
  [(0,1,3),(0,2,4),(0,3,5),(0,5,6),(0,6,7),(0,7,8),
   (1,2,5),(1,4,6),(2,3,6),(2,5,7),(2,6,8),(3,4,7),(4,5,8)]

private def edgesK1S3 : List (Nat × Nat × Nat) :=
  [(0,1,3),(0,2,4),(0,3,6),(0,5,7),(0,7,8),(0,8,9),
   (1,2,5),(1,4,7),(2,3,7),(2,6,8),(3,4,8),(4,6,9)]

private def edgesK1Ge4 : List (Nat × Nat × Nat) :=
  [(0,1,5),(0,2,6),(0,3,7),(0,4,8),(0,7,9),(0,9,10),(0,10,11),
   (1,2,7),(1,6,9),(2,5,9),(3,4,9),(3,8,10),(4,7,10),(4,9,11),(5,6,10),(7,8,11)]

private theorem core_k1_s1 : allFail edgesK1S1 9 [] = true := by decide +kernel
private theorem core_k1_s2 : allFail edgesK1S2 9 [] = true := by decide +kernel
private theorem core_k1_s3 : allFail edgesK1S3 10 [] = true := by decide +kernel
private theorem core_k1_ge4 : allFail edgesK1Ge4 12 [] = true := by decide +kernel

private theorem hit_from_core {s n : Nat} {f : Nat → Bool}
    (hs : 1 ≤ s)
    (verts : List Nat) (edges : List (Nat × Nat × Nat))
    (hfail : allFail edges verts.length [] = true)
    (hedge : ∀ e ∈ edges,
      let x := verts.getD e.1 0
      let y := verts.getD e.2.1 0
      let z := verts.getD e.2.2 0
      e.1 < verts.length ∧ e.2.1 < verts.length ∧ e.2.2 < verts.length ∧
      s ≤ x ∧ s ≤ y ∧ x ≠ y ∧ x + y = z ∧ z ≤ n) :
    Hit 1 s n f := by
  let c := verts.map f
  have hlen : c.length = verts.length := List.length_map ..
  have hmono : hasMono edges c = true :=
    allFail_sound edges verts.length hfail c hlen
  obtain ⟨e, hmem, h1, h2⟩ := hasMono_exists edges c hmono
  obtain ⟨hi, hj, hl, hsx, hsy, hne, hsum, hle⟩ := hedge e hmem
  have getD_map : ∀ i (hi : i < verts.length), c.getD i false = f (verts.getD i 0) := by
    intro i hi
    simp only [c, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem hi]
    simp
  rw [getD_map e.1 hi, getD_map e.2.1 hj] at h1
  rw [getD_map e.2.2 hl, getD_map e.1 hi] at h2
  refine ⟨verts.getD e.1 0, verts.getD e.2.1 0, hsx, hsy, hne, ?_, ?_, ?_, h1, ?_⟩
  · omega
  · omega
  · omega
  · rw [Nat.one_mul, hsum]; exact h2

theorem upper_k1_s1 (f : Nat → Bool) : Hit 1 1 9 f := by
  apply hit_from_core (by omega) [1, 2, 3, 4, 5, 6, 7, 8, 9] edgesK1S1 core_k1_s1
  intro e he
  simp only [edgesK1S1, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem lower_k1_s1 : ∃ f, ¬Hit 1 1 8 f := by
  refine ⟨fun x => decide (x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7), ?_⟩
  rintro ⟨x, y, X, Y, E, _, _, L, h, g⟩
  rw [Nat.one_mul] at L g
  have hx : x ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
  have hy : y ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all

/-- Unique sporadic exception for `k = 1, s = 1`: `D_1(1) = 9` (not `5*1 + 3 = 8`). -/
theorem sharp_k1_s1 : (∀ f, Hit 1 1 9 f) ∧ ∃ f, ¬Hit 1 1 8 f :=
  ⟨upper_k1_s1, lower_k1_s1⟩

theorem upper_k1_s2 (f : Nat → Bool) : Hit 1 2 13 f := by
  apply hit_from_core (by omega) [2, 3, 4, 5, 6, 7, 9, 11, 13] edgesK1S2 core_k1_s2
  intro e he
  simp only [edgesK1S2, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem upper_k1_s3 (f : Nat → Bool) : Hit 1 3 18 f := by
  apply hit_from_core (by omega) [3, 4, 5, 7, 8, 9, 10, 12, 15, 18] edgesK1S3 core_k1_s3
  intro e he
  simp only [edgesK1S3, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

/-- Symbolic 12-vertex forcing core proving `D_1(s) ≤ 5*s + 3` for all `s ≥ 4`. -/
theorem upper_k1_ge4 (s : Nat) (S : 4 ≤ s) (f : Nat → Bool) : Hit 1 s (top 1 s) f := by
  have htop : top 1 s = 5 * s + 3 := by unfold top; omega
  rw [htop]
  let verts : List Nat :=
    [s, s + 1, s + 2, s + 3, 2 * s, 2 * s + 1, 2 * s + 2, 2 * s + 3,
     3 * s, 3 * s + 3, 4 * s + 3, 5 * s + 3]
  apply hit_from_core (by omega) verts edgesK1Ge4 core_k1_ge4
  intro e he
  simp only [edgesK1Ge4, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [verts]
    omega

theorem sharp_k1_ge2 (s : Nat) (S : 2 ≤ s) :
    (∀ f, Hit 1 s (top 1 s) f) ∧ ∃ f, ¬Hit 1 s (top 1 s - 1) f := by
  refine ⟨fun f => ?_, lower_ge1 1 s (by omega) (by omega)⟩
  by_cases h2 : s = 2
  · subst h2; exact upper_k1_s2 f
  · by_cases h3 : s = 3
    · subst h3; exact upper_k1_s3 f
    · exact upper_k1_ge4 s (by omega) f

end CaseKEq1

/-- Complete exact classification of shifted distinct weighted Schur thresholds for ALL `k ≥ 1, s ≥ 1`. -/
theorem complete_threshold (k s : Nat) (K : 1 ≤ k) (S : 1 ≤ s) :
    (∀ f, Hit k s (threshold k s) f) ∧ ∃ f, ¬Hit k s (threshold k s - 1) f := by
  by_cases hk : k = 1
  · subst hk
    by_cases hs : s = 1
    · subst hs
      simpa [threshold] using sharp_k1_s1
    · simp only [threshold, hs, and_false, ↓reduceIte]
      exact sharp_k1_ge2 s (by omega)
  · simp only [threshold, hk, false_and, ↓reduceIte]
    exact sharp k s (by omega) S

/-- Boundary non-uniqueness for `s = 1, k ≥ 3`: flipping `2*k + 2 = 2 + k*2` produces a second
    genuinely distinct avoiding 2-colouring at `D_k(1) - 1`, normalised to agree at `1`. -/
theorem nonunique_s1_ge3 (k : Nat) (K : 3 ≤ k) :
    ∃ f₁ f₂ : Nat → Bool,
      ¬Hit k 1 (top k 1 - 1) f₁ ∧
      ¬Hit k 1 (top k 1 - 1) f₂ ∧
      f₁ 1 = f₂ 1 ∧
      f₁ (2 * k + 2) ≠ f₂ (2 * k + 2) := by
  let p := k + 2
  let m := k + 3 + k * p
  let f₁ : Nat → Bool := fun x => decide (p ≤ x ∧ x < m)
  let f₂ : Nat → Bool := fun x => decide (p ≤ x ∧ x < m ∧ x ≠ 2 * k + 2)
  have hP : k * p = k * k + 2 * k := by simp [p, Nat.mul_add, Nat.mul_comm]
  have hM : m = k * k + 3 * k + 3 := by unfold m; omega
  have hTop : top k 1 = k * k + 4 * k + 3 := by rw [top_eq_poly]; omega
  have hkk : 3 * k ≤ k * k := Nat.mul_le_mul_right k K
  have h1 : ¬Hit k 1 (top k 1 - 1) f₁ := by
    rintro ⟨x, y, X, Y, E, _, _, L, h, g⟩
    have A := Nat.mul_le_mul_left k Y
    have B := Nat.mul_le_mul_right y (show 3 ≤ k by omega)
    have I : 1 < y → 2 * k ≤ k * y := by
      intro e; simpa [Nat.mul_comm] using Nat.mul_le_mul_left k e
    have J : p < y → k * p + k ≤ k * y := by
      intro e; simpa [Nat.mul_add] using Nat.mul_le_mul_left k e
    have O : y < p → k * y ≤ k * p := fun e => Nat.mul_le_mul_left k (Nat.le_of_lt e)
    have YP : p ≤ y → k * p ≤ k * y := Nat.mul_le_mul_left k
    simp only [f₁, decide_eq_decide] at h g
    omega
  have h2 : ¬Hit k 1 (top k 1 - 1) f₂ := by
    rintro ⟨x, y, X, Y, E, _, _, L, h, g⟩
    have hkk2 : 3 * k ≤ k * k := Nat.mul_le_mul_right k K
    have I1 : 1 < y → 2 * k ≤ k * y := by
      intro e; simpa [Nat.mul_comm] using Nat.mul_le_mul_left k e
    have I2 : 2 < y → 3 * k ≤ k * y := by
      intro e; simpa [Nat.mul_comm] using Nat.mul_le_mul_left k e
    have J : p < y → k * p + k ≤ k * y := by
      intro e; simpa [Nat.mul_add] using Nat.mul_le_mul_left k e
    have O : y < p → k * y ≤ k * p := fun e => Nat.mul_le_mul_left k (Nat.le_of_lt e)
    have O1 : y ≤ k + 1 → k * y ≤ k * k + k := by
      intro e; have := Nat.mul_le_mul_left k e; rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have YP : p ≤ y → k * p ≤ k * y := Nat.mul_le_mul_left k
    have YQ : 2 * k + 2 ≤ y → 2 * (k * k) + 2 * k ≤ k * y := by
      intro e
      have := Nat.mul_le_mul_left k e
      rw [Nat.mul_add, Nat.mul_left_comm] at this
      omega
    have hy1 : y = 1 → k * y = k := fun e => by rw [e, Nat.mul_one]
    have hy2 : y = 2 → k * y = 2 * k := fun e => by rw [e, Nat.mul_comm]
    simp only [f₂, decide_eq_decide] at h g
    by_cases hy_eq1 : y = 1
    · have := hy1 hy_eq1; omega
    · by_cases hy_eq2 : y = 2
      · have := hy2 hy_eq2; omega
      · have := I2 (by omega); omega
  refine ⟨f₁, f₂, h1, h2, ?_, ?_⟩
  · have hp1 : ¬(p ≤ 1) := by unfold p; omega
    simp [f₁, f₂, hp1]
  · have hp : p ≤ 2 * k + 2 := by unfold p; omega
    have hm : 2 * k + 2 < m := by omega
    simp [f₁, f₂, hp, hm]
