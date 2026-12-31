import Records.Base
namespace Bounds
/- The coefficient of degree k in the Hamming scheme, multiplied by k!.
The state counts agreements and disagreements. -/
def K (q : Nat) : Nat → Nat → Nat → Int
  | 0, _, _ => 1
  | k+1, u, v => (u : Int) * ((q : Int)-1) * K q k (u-1) v -
                  (v : Int) * K q k u (v-1)

def H (q k : Nat) (cs : List Col) : Mat :=
  fun i j => K q k (agree cs i j) (dist cs i j)

def hit (c : Col) (s : Nat) : Vec := fun i => ind (c i == s)

theorem selectOne {xs : List Nat} (nd : xs.Nodup) {i : Nat} (hi : i ∈ xs)
    (f : Nat → Int) :
    S xs (fun j => ind (i == j) * f j) = f i := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.mem_cons] at hi
    rw [scons]
    rcases hi with rfl | h
    · have h0 : S xs (fun j => ind (i == j) * f j) = S xs (fun _ => 0) := by
        apply sc
        intro j hj
        have : i ≠ j := by grind
        simp [ind,this]
      rw [h0,sconst]; simp [ind]
    · have : i ≠ x := by grind
      rw [ih nd.2 h]
      simp [ind,this]

theorem hits {q : Nat} {c : Col} {i : Nat} (h : c i < q) :
    S (List.range q) (fun s => hit c s i) = 1 := by
  simpa [hit] using selectOne List.nodup_range (List.mem_range.mpr h) (fun _ => 1)

theorem hits2 {q : Nat} {c : Col} {i : Nat} (h : c i < q) (j : Nat) :
    S (List.range q) (fun s => hit c s i * hit c s j) = ind (c i == c j) := by
  have e := selectOne List.nodup_range (List.mem_range.mpr h) (fun s => hit c s j)
  exact e.trans (by simp [hit,ind,Eq.comm (a := c i) (b := c j)])

def contrast (q : Nat) (c : Col) (i j : Nat) : Int :=
  q * ind (c i == c j) - 1
def feature (q : Nat) (c : Col) (s : Nat) : Vec :=
  fun i => q * hit c s i - 1

theorem centre {q : Nat} {c : Col} {i j : Nat} (hi : c i < q) (hj : c j < q) :
    q * contrast q c i j =
    S (List.range q) (fun s => feature q c s i * feature q c s j) := by
  have h : S (List.range q) (fun s => feature q c s i * feature q c s j) =
      S (List.range q) (fun s => (q:Int)*q*(hit c s i * hit c s j) -
        (q:Int)*hit c s i - (q:Int)*hit c s j + 1) := by
    apply sc
    intro s _
    unfold feature
    grind
  rw [h,splus,sminus,sminus,sscale,sscale,sscale,hits hi,hits hj,hits2 hi,
    sconst,List.length_range]
  unfold contrast
  grind

theorem stepK (q k : Nat) (cs : List Col) (i j : Nat) :
    H q (k+1) cs i j = S (pick cs) (fun p =>
      contrast q p.1 i j * H q k p.2 i j) := by
  let u := agree cs i j
  let v := dist cs i j
  let a := ((q:Int)-1)*K q k (u-1) v
  let b := K q k u (v-1)
  have h : H q (k+1) cs i j =
      S (pick cs) (fun p => ind (p.1 i == p.1 j) * a - ind (p.1 i != p.1 j) * b) := by
    rw [psum cs (fun c => ind (c i == c j)*a - ind (c i != c j)*b), sminus,sInd,sInd]
    simp only [H,K,agree,dist,a,b,u,v, Int.mul_assoc]
  rw [h]
  apply sc
  intro p hp
  simp only [contrast,H,a,b,u,v,agree,dist,counts hp]
  cases h : p.1 i == p.1 j <;> simp [ind,bne,h]

theorem hpos (q : Nat) (hq : 0 < q) (k : Nat) (L : List Nat)
    (a : Vec) (cs : List Col) (ho : ok q L cs) : 0 ≤ E L a (H q k cs) := by
  induction k generalizing a cs with
  | zero =>
    change 0 ≤ E L a (fun _ _ => 1)
    rw [eone]
    have ht := tangent (S L a) 0
    have hu := tangent (S L a) (-1)
    omega
  | succ k ih =>
    rw [ec (G := fun i j => S (pick cs) (fun p =>
        contrast q p.1 i j * H q k p.2 i j)) (fun i _ j _ => stepK q k cs i j), esum]
    have h0 : S (pick cs) (fun _ => 0) = 0 := by simp [sconst]
    rw [← h0]
    apply sm
    intro p hp
    obtain ⟨hc,hr⟩ := picked ho hp
    let F := H q k p.2
    have aux : 0 ≤ (q:Int) * E L a (fun i j => contrast q p.1 i j * F i j) := by
      rw [← escale]
      let B := feature q p.1
      rw [ec (G := fun i j => S (List.range q) fun s => (B s i * B s j) * F i j)
          (fun i hi j hj => by
            rw [← Int.mul_assoc, centre (hc i hi) (hc j hj),Int.mul_comm,← sscale]
            exact sc fun s _ => Int.mul_comm _ _), esum]
      have hz : S (List.range q) (fun _ => 0) = 0 := by simp [sconst]
      rw [← hz]
      apply sm
      intro s _
      rw [eprod]
      exact ih _ _ hr
    change 0 ≤ E L a (fun i j => contrast q p.1 i j * F i j)
    exact Int.nonneg_of_mul_nonneg_right aux (by omega)

theorem fallStep (k : Nat) (cs : List Col) (f : Col → Bool) :
    fall (cs.countP f) (k+1) =
    S (pick cs) (fun p => ind (f p.1) * fall (p.2.countP f) k) := by
  rw [fall,← sInd,← psum]
  apply sc
  intro p hp
  rw [counts hp]
  cases f p.1 <;> simp [ind]

theorem restLen {cs : List Col} {p : Col × List Col} (h : p ∈ pick cs) :
    p.2.length = cs.length - 1 := by
  rw [(permPick h).length_eq,List.length_cons,Nat.add_sub_cancel]

def proj (k : Nat) (cs : List Col) : Mat :=
  fun i j => fall (agree cs i j) k

theorem project (q k : Nat) (L : List Nat) (a : Vec) (t : Int)
    (cs : List Col) (ho : ok q L cs) :
    fall cs.length k * ((2*t+1)*S L a - (q:Int)^k*t*(t+1)) ≤ E L a (proj k cs) := by
  induction k generalizing cs a with
  | zero =>
    change _ ≤ E L a (fun _ _ => 1)
    rw [eone]
    simpa [fall] using tangent (S L a) t
  | succ k ih =>
    rw [ec (F := proj (k+1) cs) (G := fun i j => S (pick cs) fun p =>
      ind (p.1 i == p.1 j) * proj k p.2 i j)
      (fun i _ j _ => fallStep k cs (fun c => c i == c j)), esum,fall,Int.mul_assoc,
      ← plen cs, ← sconst]
    apply sm
    intro p hp
    obtain ⟨hc,hr⟩ := picked ho hp
    rw [plen,← restLen hp]
    let b (s : Nat) : Vec := fun i => a i * hit p.1 s i
    have mass : S (List.range q) (fun s => S L (b s)) = S L a := by
      rw [swap]
      apply sc
      intro i hi
      unfold b
      rw [sscale,hits (hc i hi),Int.mul_one]
    rw [ec (G := fun i j => S (List.range q) fun s =>
        (hit p.1 s i * hit p.1 s j) * proj k p.2 i j) (fun i hi j _ => by
          rw [← hits2 (hc i hi) j,Int.mul_comm,← sscale]
          exact sc fun s _ => Int.mul_comm _ _), esum]
    have e : S (List.range q) (fun s =>
        fall p.2.length k * ((2*t+1)*S L (b s) - (q:Int)^k*t*(t+1))) =
        fall p.2.length k * ((2*t+1)*S L a - (q:Int)^(k+1)*t*(t+1)) := by
      rw [sscale,sminus,sscale,mass,sconst,List.length_range,Int.pow_succ]
      grind
    rw [← e]
    apply sm
    intro s _
    rw [eprod]
    exact ih _ _ hr
end Bounds
