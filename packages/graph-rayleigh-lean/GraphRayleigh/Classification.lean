import GraphRayleigh.Sharpness
import GraphRayleigh.Extremal

/-! An inverse problem with one test contrast. Everything is homogeneous
in (A,B,D,F), so integer data up to positive scale encode rational data. -/
open ContinuumWaveAlgebra
namespace GraphRayleigh

/-- A division-free decision criterion. F is the gain on mG+nH relative to mG.
The separate flat clause matters when a denominator vanishes. -/
def Feasible (m n : Nat) (A B D F : Int) : Prop :=
  let X := m*D + n*(B-D)
  let Y := m*(B-D) + n*(A-2*B+D)
  0 ≤ D ∧ D ≤ B ∧ B ≤ A ∧ B*B ≤ A*D ∧
  (B = D → F = n*D) ∧
  (m : Int)*n*B*B ≤ F*X ∧ F*Y ≤ n*A*Y - (n : Int)*n*(A-B)*(A-B)

/-- The four observations are realized on the divider and spur, up to a
single positive scale. The voltage span is nonzero. -/
def Realized (m n : Nat) (A B D F : Int) : Prop :=
  ∃ P S : Int, 0 < P ∧ 0 < S ∧ Attains m n P (S*A) (S*B) (S*D) 1 (S*F)

variable {m n : Nat} {A B D F : Int}

/-- Necessity, with no graph size, connectivity or boundary rank constraint. -/
theorem feasible_of_network {g h : Graph} {s : List Nat} {p q r : Voltage}
    (hm : 0 < m) (hn : 0 < n) (hp : Harmonic g s p)
    (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    Feasible m n (energy h p) (energy (g ++ h) q - energy g p) (energy h q)
      (gain m n g h p r) := by
  obtain ⟨hd, hdb, hba, hw⟩ := observation_gram hp hq ha
  refine ⟨hd, hdb, hba, hw, flat_response hp hq ha hr hb, ?_, upper_bound hp hq ha hr hb⟩
  rw [iadd_comm ((m : Int) * energy h q)]
  exact lower_bound hm hn hp hq ha hb

private theorem realize_at {P S T Z : Int} (hp : 0 < P) (hs : 0 < S) (ht : 0 < T)
    (h : Attains m n P (S*A) (S*B) (S*D) T (S*Z)) (eq : Z = T*F) :
    Realized m n A B D F := by
  obtain ⟨g,h,k,f,p,q,r,p0,p1,aq,ar,hp',hq,hr,e0,ea,eb,ed,ef⟩ := h
  rw [eq, show S*(T*F) = T*(S*F) by iring [S,T,F]] at ef
  exact ⟨P,S,hp,hs,g,h,k,f,p,q,r,p0,p1,aq,ar,hp',hq,hr,e0,ea,eb,ed,
    (ione_mul _).trans (imul_left_cancel_of_ne_zero (ine_of_gt ht) ef)⟩

/-- Exact interpolation weights from the slacks. Handles zero width as well. -/
private theorem weights {X Y L U : Int} (hx : 0 < X) (hy : 0 < Y)
    (hl : L ≤ F*X) (hu : F*Y ≤ U) :
    ∃ l r : Nat, 0 < l + r ∧
      l*L*Y + r*U*X = ((l : Int)+r)*X*Y*F := by
  cases ilt_or_ge L (F*X) with
  | inr le =>
    refine ⟨1, 0, Nat.zero_lt_succ 0, ?_⟩
    rw [ile_antisymm hl le]
    change 1*(F*X)*Y + 0*U*X = (1+0)*X*Y*F
    iring [X,Y,F,U]
  | inl lt =>
    obtain ⟨l, el⟩ := ieq_ofNat_of_nonneg (imul_nonneg (isub_nonneg_of_le hu) (ile_of_lt hx))
    obtain ⟨r, er⟩ := ieq_ofNat_succ_of_pos (imul_pos (isub_pos_of_lt lt) hy)
    refine ⟨l, r+1, Nat.zero_lt_succ (l+r), ?_⟩
    change Int.ofNat l * L * Y + Int.ofNat (r+1) * U * X =
      (Int.ofNat l + Int.ofNat (r+1))*X*Y*F
    rw [← el, ← er]
    iring [X,Y,L,U,F]

private theorem synthesize (hm : 0 < m) (hn : 0 < n) (h : Feasible m n A B D F) :
    Realized m n A B D F := by
  obtain ⟨hd, hdb, hba, hw, flat, hl, hu⟩ := h
  cases ilt_or_ge D B with
  | inr le =>
    have eq := ile_antisymm le hdb
    rw [flat eq, eq]
    rw [eq] at hba
    have one : (0 : Int) < 1 := iofNat_pos_of_pos (Nat.zero_lt_succ 0)
    refine ⟨1, 1, one, one, ?_⟩
    rw [ione_mul, ione_mul, ione_mul]
    exact flat_cell A D m n hd hba
  | inl lt =>
    have pos : 0 < D := by
      cases ilt_or_ge 0 D with
      | inl hp => exact hp
      | inr he =>
        have hb := ilt_of_le_of_lt hd lt
        rw [ile_antisymm he hd, imul_zero] at hw
        exact False.elim (ilt_irrefl _ (ilt_of_lt_of_le (imul_pos hb hb) hw))
    have pair := extremal_pair A B D m n pos lt hw hm hn
    obtain ⟨l,r,hlr,eq⟩ := weights pair.1 pair.2.1 hl hu
    obtain ⟨ht,P,S,hp,hs,att⟩ := four_vertex_interpolation A B D m n l r pos lt hw hm hn hlr
    exact realize_at hp hs ht att eq

private theorem unscale {S : Int} (hs : 0 < S)
    (h : Feasible m n (S*A) (S*B) (S*D) (S*F)) : Feasible m n A B D F := by
  obtain ⟨hd,hdb,hba,hw,flat,hl,hu⟩ := h
  have sq := imul_pos hs hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ile_of_mul_le_mul_right hs
    rw [izero_mul, imul_comm]
    exact hd
  · apply ile_of_mul_le_mul_right hs
    rw [imul_comm D, imul_comm B]
    exact hdb
  · apply ile_of_mul_le_mul_right hs
    rw [imul_comm B, imul_comm A]
    exact hba
  · apply ile_of_mul_le_mul_right sq
    calc
      _ = S*B*(S*B) := by iring [S,B]
      _ ≤ S*A*(S*D) := hw
      _ = _ := by iring [S,A,D]
  · intro eq
    apply imul_left_cancel_of_ne_zero (ine_of_gt hs)
    rw [flat (congrArg (S * ·) eq)]
    iring [S,↑n,D]
  · apply ile_of_mul_le_mul_right sq
    calc
      _ = (m : Int)*n*(S*B)*(S*B) := by iring [↑m,↑n,S,B]
      _ ≤ S*F*(m*(S*D) + n*(S*B-S*D)) := hl
      _ = _ := by iring [↑m,↑n,S,B,D,F]
  · let Y := m*(B-D) + n*(A-2*B+D)
    have hy : m*(S*B-S*D) + n*(S*A-2*(S*B)+S*D) = S*Y := by
      unfold Y
      iring [↑m,↑n,S,A,B,D]
    rw [hy] at hu
    apply ile_of_mul_le_mul_right sq
    change F*Y*(S*S) ≤ (n*A*Y - (n : Int)*n*(A-B)*(A-B))*(S*S)
    calc
      _ = S*F*(S*Y) := by iring [S,F,Y]
      _ ≤ n*(S*A)*(S*Y) - (n : Int)*n*(S*A-S*B)*(S*A-S*B) := hu
      _ = _ := by iring [↑n,S,A,B,Y]

/-- Exact synthesis criterion, including zero width, flat responses and poles
removed by clearing denominators. The synthesizing graph can depend on n/m. -/
theorem classification (hm : 0 < m) (hn : 0 < n) :
    Feasible m n A B D F ↔ Realized m n A B D F := by
  refine ⟨synthesize hm hn, ?_⟩
  rintro ⟨P,S,_,hs,g,h,k,f,p,q,r,_,_,aq,ar,hp,hq,hr,_,ea,eb,ed,ef⟩
  have hobs := feasible_of_network hm hn hp hq aq.symm hr ar.symm
  rw [ione_mul] at ef
  unfold gain mix at hobs
  rw [ea,eb,ed,ef] at hobs
  exact unscale hs hobs

/-- Compress an arbitrary measured network to four vertices for one contrast. -/
theorem four_vertex_reduction {g h : Graph} {s : List Nat} {p q r : Voltage}
    (hm : 0 < m) (hn : 0 < n) (hp : Harmonic g s p)
    (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    Realized m n (energy h p) (energy (g ++ h) q - energy g p) (energy h q)
      (gain m n g h p r) :=
  (classification hm hn).mp (feasible_of_network hm hn hp hq ha hr hb)

end GraphRayleigh
