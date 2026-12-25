import ContractingMemory.GridMemory

/-!
# Counting along words and the window characterization

Here the core may depend on the box part. Two results are proved.

* `Realization.card_range_run_le`: the image of `Q` under a word of length `j` has at most
  `K ^ (j + 1) * (d j + 1) ^ m` points, so at most `K ^ (H + 1)` points for `j = H`.
* `feasible_iff_windowLabeling`: `K` core values suffice for some finite dimension exactly when a
  closed set of windows of at most `H + 1` cores and `H` letters has a labeling by `Q` that is
  consistent with the transitions.

`feasible_of_determined` is the form used in constructions. It asks for a system whose observed
symbols along any `H` common letters determine the final state.
-/

namespace ContractingMemory

variable {S Q X C ι : Type*}

/-! ## Observed traces -/

/-- The values of `e` along a word, at every time from the start to the end. -/
def trace (F : S → X → X) (e : X → C) : List S → X → List C
  | [], x => [e x]
  | a :: u, x => e x :: trace F e u (F a x)

theorem trace_length (F : S → X → X) (e : X → C) (u : List S) (x : X) :
    (trace F e u x).length = u.length + 1 := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => simp [trace, ih]

theorem trace_eq_iff (F : S → X → X) (e : X → C) (u : List S) (x y : X) :
    trace F e u x = trace F e u y ↔
      ∀ i ≤ u.length, e (run F (u.take i) x) = e (run F (u.take i) y) := by
  induction u generalizing x y with
  | nil => simp [trace]
  | cons a u ih =>
    simp only [trace, List.cons.injEq, ih, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => simpa using h i (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun i hi => by simpa using h (i + 1) (by omega)⟩

theorem sameCores_of_trace_eq (F : S → X → X) (e : X → C) (u : List S) {x y : X}
    (h : trace F e u x = trace F e u y) :
    SameCores F e u x y ∧ e (run F u x) = e (run F u y) := by
  induction u generalizing x y with
  | nil => exact ⟨trivial, by simpa [trace] using h⟩
  | cons a u ih =>
    simp only [trace, List.cons.injEq] at h
    exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

/-! ## The trajectory root bound -/

namespace Realization

variable [Fintype ι] {T : S → Q → Q} {q₀ : Q} {G : Grid}

/-- **Trajectory root bound.** The image of `Q` under a word `u` of length `j` has at most
`K ^ (j + 1) * (d j + 1) ^ m` elements. -/
theorem card_range_run_le [Fintype C] (R : Realization T q₀ G C ι) (hT : Reachable T q₀)
    (u : List S) : Nat.card (Set.range (run T u)) ≤
      Fintype.card C ^ (u.length + 1) * (G.d u.length + 1) ^ Fintype.card ι := by
  classical
  choose rep hrep hπ using R.exists_rep hT
  let tr : Q → List.Vector C (u.length + 1) := fun s =>
    ⟨trace R.step Prod.fst u (rep s), trace_length _ _ _ _⟩
  let A : List.Vector C (u.length + 1) → Set (Box ι G.L) := fun v =>
    {w | ∃ s, tr s = v ∧ (run R.step u (rep s)).2 = w}
  have hA : ∀ v, Nat.card (A v) ≤ (G.d u.length + 1) ^ Fintype.card ι := by
    intro v
    refine card_le_of_boxDist_le _ _ ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have h := congrArg Subtype.val (hs.trans ht.symm)
    exact R.dist_run_le u (hrep s) (hrep t) (sameCores_of_trace_eq _ _ u h).1
  let φ : (Σ v, A v) → Set.range (run T u) := fun z =>
    ⟨run T u z.2.2.choose, _, rfl⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨_, s, rfl⟩
    refine ⟨⟨tr s, (run R.step u (rep s)).2, s, rfl, rfl⟩, Subtype.ext ?_⟩
    have hz : ∃ t, tr t = tr s ∧ (run R.step u (rep t)).2 = (run R.step u (rep s)).2 :=
      ⟨s, rfl, rfl⟩
    have h1 := hz.choose_spec
    have h2 := sameCores_of_trace_eq _ _ u (congrArg Subtype.val h1.1)
    have h3 := congrArg R.π (Prod.ext h2.2 h1.2)
    rw [R.π_run (hrep _), R.π_run (hrep _), hπ, hπ] at h3
    exact h3
  calc Nat.card (Set.range (run T u)) ≤ Nat.card (Σ v, A v) :=
        Nat.card_le_card_of_surjective φ hφ
    _ = ∑ v, Nat.card (A v) := Nat.card_sigma
    _ ≤ ∑ _v : List.Vector C (u.length + 1), (G.d u.length + 1) ^ Fintype.card ι :=
        Finset.sum_le_sum fun v _ => hA v
    _ = _ := by simp [card_vector]

end Realization

/-- At the horizon the image of a word has at most `K ^ (H + 1)` elements. -/
theorem Feasible.card_range_run_le {T : S → Q → Q} {q₀ : Q} {G : Grid} {K : ℕ}
    (h : Feasible T q₀ G K) (hT : Reachable T q₀) (u : List S) (hu : u.length = G.H) :
    Nat.card (Set.range (run T u)) ≤ K ^ (G.H + 1) := by
  obtain ⟨m, ⟨R⟩⟩ := h
  simpa [hu] using R.card_range_run_le hT u

/-- One core value suffices exactly when every word of length `H` is constant. -/
theorem feasible_one_iff [Finite Q] {T : S → Q → Q} {q₀ : Q} (G : Grid) (hT : Reachable T q₀) :
    Feasible T q₀ G 1 ↔ classes T G.H = 1 := by
  have : Nonempty Q := ⟨q₀⟩
  constructor
  · intro h
    refine (classes_eq_one_iff T G.H).2 fun u hu s t => ?_
    have h1 := h.card_range_run_le hT u hu
    rw [one_pow] at h1
    have h2 : Subsingleton (Set.range (run T u)) :=
      Finite.card_le_one_iff_subsingleton.1 h1
    exact congrArg Subtype.val (h2.elim ⟨_, s, rfl⟩ ⟨_, t, rfl⟩)
  · intro h
    have := (autonomous_minimum G hT).1.feasible
    rwa [h] at this

theorem not_feasible_zero {T : S → Q → Q} {q₀ : Q} (G : Grid) : ¬Feasible T q₀ G 0 := by
  rintro ⟨m, ⟨R⟩⟩
  exact R.init.1.elim0

/-! ## Windows -/

/-- A window. It lists the pairs of an old core and the next letter, newest first, together with
the current core. -/
abbrev Window (S C : Type*) := List (C × S) × C

/-- Append a letter and a core, and drop the oldest pair when more than `H` pairs are present. -/
def Window.shift (H : ℕ) (v : Window S C) (a : S) (b : C) : Window S C :=
  (((v.2, a) :: v.1).take H, b)

/-- A labeling of a closed set of windows. -/
structure WindowLabeling (T : S → Q → Q) (q₀ : Q) (H : ℕ) (C : Type*) where
  /-- the chosen windows -/
  V : Set (Window S C)
  /-- the label of a window -/
  D : Window S C → Q
  length_le : ∀ v ∈ V, v.1.length ≤ H
  /-- the core of the initial window -/
  c₀ : C
  start_mem : ([], c₀) ∈ V
  start_label : D ([], c₀) = q₀
  closed : ∀ v ∈ V, ∀ a, ∃ b, v.shift H a b ∈ V ∧ D (v.shift H a b) = T a (D v)

/-! ### From a determined system to a labeling -/

/-- The untruncated history of a run. The word is given newest letter first. -/
def history (F : S → X → X) (e : X → C) (x₀ : X) : List S → List (C × S)
  | [] => []
  | a :: r => (e (run F r.reverse x₀), a) :: history F e x₀ r

theorem history_map_snd (F : S → X → X) (e : X → C) (x₀ : X) (r : List S) :
    (history F e x₀ r).map Prod.snd = r := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [history, ih]

theorem history_length (F : S → X → X) (e : X → C) (x₀ : X) (r : List S) :
    (history F e x₀ r).length = r.length := by
  rw [← congrArg List.length (history_map_snd F e x₀ r), List.length_map]

/-- The window observed at the end of a word. -/
def window (F : S → X → X) (e : X → C) (x₀ : X) (H : ℕ) (r : List S) : Window S C :=
  ((history F e x₀ r).take H, e (run F r.reverse x₀))

theorem window_cons (F : S → X → X) (e : X → C) (x₀ : X) (H : ℕ) (a : S) (r : List S) :
    window F e x₀ H (a :: r) =
      (window F e x₀ H r).shift H a (e (run F (a :: r).reverse x₀)) := by
  cases H with
  | zero => simp [window, Window.shift]
  | succ H => simp [window, Window.shift, history, List.take_take]

/-- Equal windows with `j` pairs come from a common word of length `j` along which the observed
symbols agree. -/
theorem exists_common_suffix (F : S → X → X) (e : X → C) (x₀ : X) (j : ℕ) (r r' : List S)
    (hr : j ≤ r.length) (hr' : j ≤ r'.length)
    (h : (history F e x₀ r).take j = (history F e x₀ r').take j)
    (hc : e (run F r.reverse x₀) = e (run F r'.reverse x₀)) :
    ∃ u : List S, u.length = j ∧ ∃ x ∈ reachSet F x₀, ∃ y ∈ reachSet F x₀,
      run F r.reverse x₀ = run F u x ∧ run F r'.reverse x₀ = run F u y ∧
        trace F e u x = trace F e u y := by
  have key : ∀ (j : ℕ) (r r' v : List S), j ≤ r.length → j ≤ r'.length →
      (history F e x₀ r).take j = (history F e x₀ r').take j →
      trace F e v (run F r.reverse x₀) = trace F e v (run F r'.reverse x₀) →
      ∃ u : List S, u.length = j + v.length ∧ ∃ x ∈ reachSet F x₀, ∃ y ∈ reachSet F x₀,
        run F v (run F r.reverse x₀) = run F u x ∧ run F v (run F r'.reverse x₀) = run F u y ∧
          trace F e u x = trace F e u y := by
    intro j
    induction j with
    | zero =>
      intro r r' v _ _ _ ht
      exact ⟨v, by simp, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl, rfl, ht⟩
    | succ j ih =>
      intro r r' v h1 h2 h3 ht
      cases r with
      | nil => simp at h1
      | cons a r =>
        cases r' with
        | nil => simp at h2
        | cons a' r' =>
          simp only [history, List.take_succ_cons, List.cons.injEq, Prod.mk.injEq] at h3
          obtain ⟨⟨h4, rfl⟩, h5⟩ := h3
          have h6 : ∀ s : List S, run F (a :: s).reverse x₀ = F a (run F s.reverse x₀) := by
            intro s; rw [List.reverse_cons, run_concat]
          rw [h6, h6] at ht
          obtain ⟨u, hu, x, hx, y, hy, h7, h8, h9⟩ := ih r r' (a :: v)
            (by simpa using h1) (by simpa using h2) h5 (by simp only [trace, h4, ht])
          exact ⟨u, by rw [hu, List.length_cons]; omega, x, hx, y, hy, by
            rw [h6]; exact h7, by rw [h6]; exact h8, h9⟩
  simpa using key j r r' [] hr hr' h (by simp [trace, hc])

/-- A system covering the automaton, in which the observed symbols along `H` common letters
determine the final state, gives a labeling of its observed windows. -/
theorem windowLabeling_of_determined {T : S → Q → Q} {q₀ : Q} (F : S → X → X) (x₀ : X) (p : X → Q)
    (e : X → C) (H : ℕ) (hp₀ : p x₀ = q₀)
    (hp : ∀ x ∈ reachSet F x₀, ∀ a, p (F a x) = T a (p x))
    (hdet : ∀ u : List S, u.length = H → ∀ x ∈ reachSet F x₀, ∀ y ∈ reachSet F x₀,
      trace F e u x = trace F e u y → p (run F u x) = p (run F u y)) :
    ∃ W : WindowLabeling T q₀ H C, ∀ v, v ∈ W.V ↔ ∃ r, window F e x₀ H r = v := by
  classical
  have key : ∀ r r' : List S, window F e x₀ H r = window F e x₀ H r' →
      p (run F r.reverse x₀) = p (run F r'.reverse x₀) := by
    intro r r' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [window] at h1 h2
    have hlen := congrArg List.length h1
    simp only [List.length_take, history_length] at hlen
    rcases lt_or_ge r.length H with hr | hr
    · have hr' : r'.length < H := by omega
      rw [List.take_of_length_le (by rw [history_length]; omega),
        List.take_of_length_le (by rw [history_length]; omega)] at h1
      have h3 := congrArg (List.map Prod.snd) h1
      rw [history_map_snd, history_map_snd] at h3
      rw [h3]
    · obtain ⟨u, hu, x, hx, y, hy, h3, h4, h5⟩ :=
        exists_common_suffix F e x₀ H r r' hr (by omega) h1 h2
      rw [h3, h4]
      exact hdet u hu x hx y hy h5
  let D : Window S C → Q := fun v =>
    if h : ∃ r, window F e x₀ H r = v then p (run F h.choose.reverse x₀) else q₀
  have hD : ∀ r, D (window F e x₀ H r) = p (run F r.reverse x₀) := by
    intro r
    have h : ∃ r', window F e x₀ H r' = window F e x₀ H r := ⟨r, rfl⟩
    simp only [D, dite_eq_left h]
    exact key _ _ h.choose_spec
  refine ⟨⟨{v | ∃ r, window F e x₀ H r = v}, D, ?_, e x₀, ⟨[], by simp [window, history]⟩, ?_, ?_⟩,
    fun v => Iff.rfl⟩
  · rintro _ ⟨r, rfl⟩
    simp [window]
  · have := hD []
    simpa [window, history, hp₀] using this
  · rintro _ ⟨r, rfl⟩ a
    refine ⟨e (run F (a :: r).reverse x₀), ⟨a :: r, window_cons F e x₀ H a r⟩, ?_⟩
    rw [← window_cons, hD, hD, List.reverse_cons, run_concat]
    exact hp _ ⟨_, rfl⟩ a

/-! ### From a labeling to a realization -/

section Sufficiency

variable {β : Type*} {G : Grid}

/-- The box part of a history. The `i`-th newest pair is written as a binary word at scale
`d i`. -/
noncomputable def historyBox (G : Grid) (code : C × S → β → Bool) (h : List (C × S)) :
    Box (Fin G.H × β) G.L := fun i =>
  if (h[(i.1 : ℕ)]?).elim false (fun z => code z i.2) then
    ⟨G.d i.1, Nat.lt_succ_of_le (G.d_antitone (Nat.zero_le _))⟩ else 0

theorem historyBox_injective {code : C × S → β → Bool} (hcode : Function.Injective code)
    (hne : ∀ z, ∃ b, code z b = true) {h h' : List (C × S)} (hl : h.length ≤ G.H)
    (hl' : h'.length ≤ G.H) (he : historyBox G code h = historyBox G code h') : h = h' := by
  refine List.ext_getElem? fun n => ?_
  rcases lt_or_ge n G.H with hn | hn
  · have h1 : ∀ b, (h[n]?).elim false (fun z => code z b) =
        (h'[n]?).elim false (fun z => code z b) := by
      intro b
      have h2 := congrArg Fin.val (congrFun he (⟨n, hn⟩, b))
      have h3 := G.d_pos hn
      unfold historyBox at h2
      cases h4 : (h[n]?).elim false (fun z => code z b) <;>
        cases h5 : (h'[n]?).elim false (fun z => code z b) <;> simp_all
    cases h4 : h[n]? with
    | none =>
      cases h5 : h'[n]? with
      | none => rfl
      | some z =>
        obtain ⟨b, hb⟩ := hne z
        have := h1 b
        simp [h4, h5, hb] at this
    | some y =>
      cases h5 : h'[n]? with
      | none =>
        obtain ⟨b, hb⟩ := hne y
        have := h1 b
        simp [h4, h5, hb] at this
      | some z =>
        congr 1
        exact hcode (funext fun b => by simpa [h4, h5] using h1 b)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- A common new pair moves every older disagreement to the next scale. -/
theorem historyBox_contraction [Fintype β] (code : C × S → β → Bool) (z : C × S)
    (h h' : List (C × S)) :
    (boxDist (historyBox G code ((z :: h).take G.H)) (historyBox G code ((z :: h').take G.H)) : ℝ) ≤
      G.q * boxDist (historyBox G code h) (historyBox G code h') := by
  have hq : (0 : ℝ) ≤ G.q * boxDist (historyBox G code h) (historyBox G code h') :=
    mul_nonneg G.q_pos.le (Nat.cast_nonneg _)
  rw [← Nat.le_floor_iff hq, boxDist_le_iff]
  rintro ⟨⟨n, hn⟩, b⟩
  have hget : ∀ l : List (C × S), ((z :: l).take G.H)[n]? = (z :: l)[n]? := fun l =>
    List.getElem?_take_of_lt hn
  cases n with
  | zero => simp [historyBox, hget]
  | succ n =>
    by_cases heq : (h[n]?).elim false (fun z => code z b) =
        (h'[n]?).elim false (fun z => code z b)
    · simp [historyBox, hget, heq]
    · have h1 : G.d n ≤ boxDist (historyBox G code h) (historyBox G code h') := by
        refine le_trans ?_ (dist_le_boxDist _ _ (⟨n, by omega⟩, b))
        unfold historyBox
        cases h4 : (h[n]?).elim false (fun z => code z b) <;>
          cases h5 : (h'[n]?).elim false (fun z => code z b) <;> simp_all
      have h2 : G.d (n + 1) ≤ ⌊G.q * boxDist (historyBox G code h) (historyBox G code h')⌋₊ :=
        Nat.le_floor ((G.d_succ_le_mul n).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) G.q_pos.le))
      refine le_trans ?_ h2
      unfold historyBox
      simp only [hget, List.getElem?_cons_succ]
      split_ifs <;> simp

variable {T : S → Q → Q} {q₀ : Q}

/-- A labeling of windows gives a realization whose box stores the last `H` pairs. -/
theorem exists_realization_of_windowLabeling [Fintype β] (W : WindowLabeling T q₀ G.H C)
    (code : C × S → β → Bool) (hcode : Function.Injective code)
    (hne : ∀ z, ∃ b, code z b = true) :
    Nonempty (Realization T q₀ G C (Fin G.H × β)) := by
  classical
  choose nxt h1 h2 using W.closed
  let F : S → W.V → W.V := fun a v => ⟨v.1.shift G.H a (nxt v.1 v.2 a), h1 v.1 v.2 a⟩
  let enc : W.V → C × Box (Fin G.H × β) G.L := fun v => (v.1.2, historyBox G code v.1.1)
  have henc : Function.Injective enc := by
    intro v v' h
    exact Subtype.ext (Prod.ext (historyBox_injective hcode hne (W.length_le _ v.2)
      (W.length_le _ v'.2) (congrArg Prod.snd h)) (congrArg Prod.fst h))
  refine ⟨Realization.ofSystem T q₀ G F ⟨_, W.start_mem⟩ (fun v => W.D v.1) W.start_label
    (fun v _ a => h2 v.1 v.2 a) enc henc ?_⟩
  rintro a ⟨⟨h, c⟩, hv⟩ _ ⟨⟨h', c'⟩, hv'⟩ _ hc
  obtain rfl : c = c' := hc
  exact historyBox_contraction code (c, a) h h'

end Sufficiency

/-- A nonzero binary word for every element of a finite type. -/
theorem exists_binary_code (B : Type*) [Fintype B] {b : ℕ} (hb : Fintype.card B < 2 ^ b) :
    ∃ code : B → Fin b → Bool, Function.Injective code ∧ ∀ z, ∃ i, code z i = true := by
  classical
  let e := Fintype.equivFin B
  have hlt : ∀ z, (e z : ℕ) + 1 < 2 ^ b := fun z => by have := (e z).2; omega
  have hbit : ∀ n < 2 ^ b, ∀ i, b ≤ i → n.testBit i = false := fun n hn i hi =>
    Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by norm_num) hi))
  refine ⟨fun z i => ((e z : ℕ) + 1).testBit i, fun z z' h => ?_, fun z => ?_⟩
  · have : (e z : ℕ) + 1 = e z' + 1 := Nat.eq_of_testBit_eq fun i => by
      rcases lt_or_ge i b with hi | hi
      · exact congrFun h ⟨i, hi⟩
      · rw [hbit _ (hlt z) i hi, hbit _ (hlt z') i hi]
    exact e.injective (Fin.ext (by omega))
  · by_contra hcon
    push Not at hcon
    have : (e z : ℕ) + 1 = 0 := Nat.eq_of_testBit_eq fun i => by
      rcases lt_or_ge i b with hi | hi
      · simpa using hcon ⟨i, hi⟩
      · rw [hbit _ (hlt z) i hi, Nat.zero_testBit]
    omega

/-- A labeling gives a realization in dimension `H * ⌈log₂ (K |S| + 1)⌉`. -/
theorem realization_of_windowLabeling_dim [Fintype S] {T : S → Q → Q} {q₀ : Q} {G : Grid} {K : ℕ}
    (W : WindowLabeling T q₀ G.H (Fin K)) :
    Nonempty (Realization T q₀ G (Fin K) (Fin (G.H * Nat.clog 2 (K * Fintype.card S + 1)))) := by
  obtain ⟨code, h1, h2⟩ := exists_binary_code (Fin K × S)
    (b := Nat.clog 2 (K * Fintype.card S + 1)) (by
      have := Nat.le_pow_clog (b := 2) (by norm_num) (K * Fintype.card S + 1)
      simp only [Fintype.card_prod, Fintype.card_fin]
      omega)
  obtain ⟨R⟩ := exists_realization_of_windowLabeling W code h1 h2
  obtain ⟨R', _⟩ := R.relabel (Equiv.refl _) finProdFinEquiv.symm
  exact ⟨R'⟩

/-- A realization labels its observed windows. -/
theorem Realization.exists_windowLabeling [Fintype ι] {T : S → Q → Q} {q₀ : Q} {G : Grid}
    (R : Realization T q₀ G C ι) : Nonempty (WindowLabeling T q₀ G.H C) := by
  obtain ⟨W, _⟩ := windowLabeling_of_determined (T := T) (q₀ := q₀) R.step R.init R.π Prod.fst G.H
    R.π_init R.π_step fun u hu x hx y hy h => by
      obtain ⟨h1, h2⟩ := sameCores_of_trace_eq _ _ u h
      exact congrArg R.π (Prod.ext h2 (R.box_eq_of_sameCores u hu hx hy h1))
  exact ⟨W⟩

/-- **Window characterization.** `K` core values suffice in some finite dimension exactly when a
closed set of windows has a consistent labeling. -/
theorem feasible_iff_windowLabeling [Fintype S] {T : S → Q → Q} {q₀ : Q} {G : Grid} {K : ℕ} :
    Feasible T q₀ G K ↔ Nonempty (WindowLabeling T q₀ G.H (Fin K)) := by
  constructor
  · rintro ⟨m, ⟨R⟩⟩
    exact R.exists_windowLabeling
  · rintro ⟨W⟩
    exact ⟨_, realization_of_windowLabeling_dim W⟩

/-- Dimension `H * ⌈log₂ (K |S| + 1)⌉` is always enough. -/
theorem Feasible.exists_dim [Fintype S] {T : S → Q → Q} {q₀ : Q} {G : Grid} {K : ℕ}
    (h : Feasible T q₀ G K) :
    Nonempty (Realization T q₀ G (Fin K) (Fin (G.H * Nat.clog 2 (K * Fintype.card S + 1)))) := by
  obtain ⟨W⟩ := feasible_iff_windowLabeling.1 h
  exact realization_of_windowLabeling_dim W

/-- The form used in constructions. If the observed symbols along `H` common letters determine the
final state then `|C|` core values suffice. -/
theorem feasible_of_determined [Fintype S] [Fintype C] {T : S → Q → Q} {q₀ : Q} {G : Grid}
    (F : S → X → X) (x₀ : X) (p : X → Q) (e : X → C) (hp₀ : p x₀ = q₀)
    (hp : ∀ x a, p (F a x) = T a (p x))
    (hdet : ∀ u : List S, u.length = G.H → ∀ x y,
      trace F e u x = trace F e u y → p (run F u x) = p (run F u y)) :
    Feasible T q₀ G (Fintype.card C) := by
  classical
  let ec := Fintype.equivFin C
  obtain ⟨W, _⟩ := windowLabeling_of_determined (T := T) (q₀ := q₀) F x₀ p (fun x => ec (e x)) G.H
    hp₀ (fun x _ a => hp x a) fun u hu x _ y _ h => hdet u hu x y (by
      rw [trace_eq_iff] at h ⊢
      exact fun i hi => ec.injective (h i hi))
  exact feasible_iff_windowLabeling.2 ⟨W⟩

/-- More core values never hurt. -/
theorem Feasible.mono [Fintype S] {T : S → Q → Q} {q₀ : Q} {G : Grid} {K K' : ℕ}
    (h : Feasible T q₀ G K) (hK : K ≤ K') : Feasible T q₀ G K' := by
  obtain ⟨m, ⟨R⟩⟩ := h
  obtain ⟨W, _⟩ := windowLabeling_of_determined (T := T) (q₀ := q₀) R.step R.init R.π
    (fun x => Fin.castLE hK x.1) G.H R.π_init R.π_step fun u hu x hx y hy h => by
      have h' : trace R.step Prod.fst u x = trace R.step Prod.fst u y := by
        rw [trace_eq_iff] at h ⊢
        exact fun i hi => Fin.castLE_injective hK (h i hi)
      obtain ⟨h1, h2⟩ := sameCores_of_trace_eq _ _ u h'
      exact congrArg R.π (Prod.ext h2 (R.box_eq_of_sameCores u hu hx hy h1))
  exact feasible_iff_windowLabeling.2 ⟨W⟩

end ContractingMemory
