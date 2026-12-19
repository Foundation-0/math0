import Init

namespace Extremes

abbrev W := List (Nat × Nat)

def scan (k d : Nat) (P : Nat → Prop) : List Nat → Nat → Prop
  | [], c => c ≤ k ∧ P c
  | x :: w, c => c ≤ k ∧ scan k d P w
      (if x < d then 0 else if x = d then c+1 else c)

def ok (k : Nat) (w : List Nat) :=
  ∀ d, scan k d (fun _ => True) w 0

def legal (k N : Nat) (w : W) :=
  (∀ x ∈ w, x.1 + x.2 + 1 = N) ∧
  ok k (w.map Prod.fst) ∧ ok k (w.map Prod.snd)

def cnt (d : Nat) (w : List Nat) := w.countP (· < d)

variable {k d c N : Nat} {w : List Nat}

theorem step (h : scan k d (fun _ => True) w c) :
    cnt (d+1) w + c ≤ cnt d w * (k+1) + k := by
  induction w generalizing c with
  | nil => simpa [cnt] using h.1
  | cons x w ih =>
    rw [scan] at h
    have r := ih h.2
    have := h.1
    simp only [cnt, List.countP_cons, decide_eq_true_eq] at r ⊢
    simp only [Nat.add_mul]
    split <;> split <;> simp only [Nat.zero_mul, Nat.one_mul] <;> grind

theorem side (h : ok k w) (d : Nat) : cnt d w + 1 ≤ (k+1)^d := by
  induction d with
  | zero => simp [cnt]
  | succ d ih =>
    rw [Nat.pow_succ]
    have a := Nat.mul_le_mul_right (k+1) ih
    rw [Nat.add_mul, Nat.one_mul] at a
    have := step (h d)
    omega

theorem cut {v : W} {a b : Nat} (h : legal k (a+b) v) :
    v.length + 2 ≤ (k+1)^a + (k+1)^b := by
  have s : v.length = cnt a (v.map Prod.fst) + cnt b (v.map Prod.snd) := by
    have g := h.1
    clear h
    induction v with
    | nil => rfl
    | cons x v ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at g
      have := ih g.2
      have := g.1
      simp only [List.length_cons, List.map_cons, cnt, List.countP_cons,
        decide_eq_true_eq] at *
      split <;> split <;> omega
  have := side h.2.1 a
  have := side h.2.2 b
  omega

def weave {α : Type} (w : List α) (x y : α) : Nat → List α
  | 0 => w
  | t+1 => w ++ x :: y :: weave w x y t

theorem block {v : List Nat} (b : ∀ x ∈ w, x < N)
    (hc : c ≤ k)
    (h : ∀ i, d = i+1 → i ≠ N → scan k i (fun _ => True) w c)
    (g : ∀ z, z ≤ k → (d = 0 ∨ d = N+1 → z ≤ c) →
      scan k d (fun _ => True) v z) :
    scan k d (fun _ => True) (w.map Nat.succ ++ v) c := by
  induction w generalizing c with
  | nil => exact g c hc (by omega)
  | cons x w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at b
    simp only [List.map_cons, List.cons_append, scan]
    refine ⟨hc, ih b.2 ?_ ?_ ?_⟩
    · cases d with
      | zero => simpa using hc
      | succ i =>
        by_cases e : i = N
        · simp [e, b.1]
        · have u := (h i rfl e).2
          cases w <;> simpa using u.1
    · intro i e ne
      subst d
      simpa using (h i rfl ne).2
    · intro z hz he
      exact g z hz (by grind)

theorem build (hk : 0 < k) (h : ok k w) (b : ∀ x ∈ w, x < N)
    {x y : Nat} (e : x = 0 ∧ y = N+1 ∨ x = N+1 ∧ y = 0) :
    ok k (weave (w.map Nat.succ) x y k) := by
  intro d
  suffices ∀ t c, t ≤ k → c ≤ k → (d = 0 → c+t ≤ k) →
      (0 < d → x ≠ 0 ∨ d ≠ N+1 → c = 0) →
      scan k d (fun _ => True) (weave (w.map Nat.succ) x y t) c from
    this k 0 (by omega) (by omega) (by omega) (by omega)
  intro t c ht hc hu hv
  induction t generalizing c with
  | zero =>
    rw [weave, ← List.append_nil (w.map Nat.succ)]
    apply block b hc
    · intro i e ne
      rw [hv (by omega) (by omega)]
      exact h i
    · exact fun z hz _ => ⟨hz,trivial⟩
  | succ t ih =>
    rw [weave]
    apply block b hc
    · intro i e ne
      rw [hv (by omega) (by omega)]
      exact h i
    · intro z hz he
      simp only [scan]
      refine ⟨hz, ?_, ih _ (by omega) ?_ ?_ ?_⟩ <;> grind

def up (p : Nat × Nat) := (p.1+1, p.2+1)

def grow (k N : Nat) (v : W) :=
  weave (v.map up) (0,N+1) (N+1,0) k

theorem proj (v : W) (f : Nat × Nat → Nat) (a : ∀ p, f (up p) = (f p).succ) :
    (grow k N v).map f =
      weave ((v.map f).map Nat.succ) (f (0,N+1)) (f (N+1,0)) k := by
  unfold grow
  have e : (v.map up).map f = (v.map f).map Nat.succ := by
    simp only [List.map_map]
    rw [show f ∘ up = Nat.succ ∘ f from funext a]
  induction k with
  | zero => exact e
  | succ k ih => simp only [weave, List.map_append, List.map_cons, e, ih]

theorem growOK {v : W} (hk : 0 < k) (h : legal k N v) :
    legal k (N+2) (grow k N v) := by
  refine ⟨?_, ?_, ?_⟩
  · have g := h.1
    clear h hk
    unfold grow
    induction k with
    | zero => simp [weave, up]; grind
    | succ k ih =>
      simp only [weave, List.mem_append, List.mem_map, List.mem_cons]
      unfold up at *
      grind
  · rw [proj v _ (fun _ => rfl)]
    apply build hk h.2.1 (N := N)
    · simp only [List.mem_map]
      grind [legal]
    · exact .inl ⟨rfl,rfl⟩
  · rw [proj v _ (fun _ => rfl)]
    apply build hk h.2.2 (N := N)
    · simp only [List.mem_map]
      grind [legal]
    · exact .inr ⟨rfl,rfl⟩

theorem size (v : W) : (grow k N v).length + 2 = (v.length + 2) * (k+1) := by
  unfold grow
  induction k with
  | zero => simp [weave]
  | succ k ih =>
    rw [weave, List.length_append, List.length_map, List.length_cons,
        List.length_cons, Nat.mul_succ]
    omega

def word (k b : Nat) : Nat → W
  | 0 => List.replicate (b*k) (0,0)
  | r+1 => grow k (r+(r+b)) (word k b r)

theorem base (m : Nat) (h : m ≤ k) : ok k (List.replicate m 0) := by
  intro d
  suffices ∀ c, c+m ≤ k →
      scan k d (fun _ => True) (List.replicate m 0) c from this 0 (by omega)
  clear h
  induction m with
  | zero => exact fun c hc => ⟨hc, trivial⟩
  | succ m ih =>
    intro c hc
    rw [List.replicate_succ, scan]
    exact ⟨by omega, ih _ (by split <;> grind)⟩

theorem attain {b : Nat} (hk : 0 < k) (hb : b ≤ 1) (r : Nat) :
    legal k (r+(r+b)) (word k b r) ∧
    (word k b r).length + 2 = (k+1)^r + (k+1)^(r+b) := by
  induction r with
  | zero =>
    have h := base (b*k) (by simpa using Nat.mul_le_mul_right k hb)
    have e : b = 0 ∨ b = 1 := by omega
    rcases e with rfl | rfl <;> simp [word, legal] at h ⊢
    · exact h
    · exact ⟨h, by omega⟩
  | succ r ih =>
    rw [word, show r+1+(r+1+b) = r+(r+b)+2 by omega]
    refine ⟨growOK hk ih.1, ?_⟩
    rw [size, ih.2, Nat.add_mul, show r+1+b = r+b+1 by omega,
      Nat.pow_succ, Nat.pow_succ _ (r+b)]

theorem sharp {b : Nat} (hk : 0 < k) (hb : b ≤ 1) (r : Nat) :
    legal k (r+(r+b)) (word k b r) ∧
    (word k b r).length + 2 = (k+1)^r + (k+1)^(r+b) ∧
    ∀ v, legal k (r+(r+b)) v → v.length ≤ (word k b r).length := by
  obtain ⟨h,e⟩ := attain hk hb r
  refine ⟨h,e,fun v hv => ?_⟩
  have := cut hv
  omega

end Extremes
