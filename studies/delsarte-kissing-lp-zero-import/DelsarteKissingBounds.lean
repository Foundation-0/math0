/- Integer Delsarte certificates. A common B > 0 represents all entries x/B.
   E x B n p is B^n p(x/B) for coefficients through degree n, low first. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
abbrev Poly := List Int

def E (x B : Int) : Nat → Poly → Int
  | _, [] => 0
  | 0, a::_ => a
  | n+1, a::p => a * B^(n+1) + x * E x B n p

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def sc (c : Int) : Poly → Poly
  | [] => []
  | a::p => (c*a)::sc c p

def lin (a c : Int) (p : Poly) := plus (sc a p) (0::sc c p)

theorem e_nil (x B : Int) (n : Nat) : E x B n [] = 0 := by cases n <;> rfl

theorem e_plus (x B : Int) (n : Nat) (p q : Poly) :
    E x B n (plus p q) = E x B n p + E x B n q := by
  induction n generalizing p q with
  | zero => cases p <;> cases q <;> simp [E, plus]
  | succ n ih =>
    cases p <;> cases q <;> simp [E, plus, e_nil, ih, Int.add_mul, Int.mul_add]
    rw [Int.add_assoc, Int.add_left_comm (_ * B^_) (x * _), Int.add_assoc]

theorem e_sc (x B : Int) (n : Nat) (c : Int) (p : Poly) :
    E x B n (sc c p) = c * E x B n p := by
  induction n generalizing p with
  | zero => cases p <;> simp [E, sc]
  | succ n ih =>
    cases p <;> simp [E, sc, ih, Int.mul_add, Int.mul_assoc]
    rw [Int.mul_left_comm x c]

theorem e_up (x B : Int) (n : Nat) (p : Poly) (h : p.length ≤ n+1) :
    E x B (n+1) p = B * E x B n p := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [E]
    | cons a p =>
      cases p with
      | nil => simp [E, Int.pow_one, Int.mul_comm]
      | cons => exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (by simp) h))
  | succ n ih =>
    cases p with
    | nil => simp [E]
    | cons a p =>
      have hp := Nat.le_of_succ_le_succ h
      rw [E, ih p hp, E, Int.mul_add, Int.pow_succ B (n+1),
        ← Int.mul_assoc, Int.mul_comm _ B, Int.mul_left_comm x B]

theorem e_lin (x B : Int) (n : Nat) (a c : Int) (p : Poly) (h : p.length ≤ n+1) :
    E x B (n+1) (lin a c p) = (a*B+c*x) * E x B n p := by
  unfold lin
  rw [e_plus, e_sc, e_up x B n p h, E, Int.zero_mul, Int.zero_add, e_sc,
      Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm x c]

theorem e_diag (B : Int) (n : Nat) (p : Poly) :
    E B B n p = E 1 1 n p * B^n := by
  induction n generalizing p with
  | zero => cases p <;> simp [E]
  | succ n ih =>
    cases p with
    | nil => simp [E]
    | cons a p =>
      rw [E, E, ih, Int.one_pow, Int.mul_one, Int.one_mul, Int.add_mul,
          Int.pow_succ, Int.mul_comm B, Int.mul_assoc]

theorem len_sc (c : Int) (p : Poly) : (sc c p).length = p.length := by
  induction p <;> simp_all [sc]

theorem len_plus {p q : Poly} {n : Nat} (hp : p.length ≤ n) (hq : q.length ≤ n) :
    (plus p q).length ≤ n := by
  induction p generalizing q n with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q =>
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hp)
      | succ n => exact Nat.succ_le_succ (ih (q := q) (n := n) (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

theorem len_lin {p : Poly} {n : Nat} (a c : Int) (hp : p.length ≤ n+1) :
    (lin a c p).length ≤ n+2 :=
  len_plus (by rw [len_sc]; exact Nat.le_succ_of_le hp)
    (by rw [List.length_cons, len_sc]; exact Nat.succ_le_succ hp)


def Safe (n : Nat) (p : Poly) : Prop :=
  p.length ≤ n+1 ∧ ∀ x B : Int, 0 < B → -B ≤ x → 2*x ≤ B → 0 ≤ E x B n p

theorem constantSafe (a : Int) (h : 0 ≤ a) : Safe 0 [a] :=
  ⟨Nat.le_refl _, fun _ _ _ _ _ => h⟩

variable {n : Nat} {p q : Poly}

theorem Safe.add (hp : Safe n p) (hq : Safe n q) : Safe n (plus p q) :=
  ⟨len_plus hp.1 hq.1, fun x B hb hl hr => by
    rw [e_plus]
    exact Int.add_nonneg (hp.2 x B hb hl hr) (hq.2 x B hb hl hr)⟩

theorem Safe.step (hp : Safe n p) (a c : Int)
    (h : ∀ x B : Int, 0 < B → -B ≤ x → 2*x ≤ B → 0 ≤ a*B+c*x) :
    Safe (n+1) (lin a c p) :=
  ⟨len_lin a c hp.1, fun x B hb hl hr => by
    rw [e_lin x B n a c p hp.1]
    exact Int.mul_nonneg (h x B hb hl hr) (hp.2 x B hb hl hr)⟩

def pad := lin 1 0
def U := lin 1 (-2)
def V := lin 1 1

theorem Safe.pad (hp : Safe n p) : Safe (n+1) (_root_.pad p) :=
  hp.step 1 0 (fun _ _ h _ _ => by rw [Int.one_mul, Int.zero_mul, Int.add_zero]; exact Int.le_of_lt h)

theorem Safe.u (hp : Safe n p) : Safe (n+1) (U p) :=
  hp.step 1 (-2) (fun _ _ _ _ h => by
    rw [Int.one_mul, Int.neg_mul, ← Int.sub_eq_add_neg]; exact Int.sub_nonneg_of_le h)

theorem Safe.v (hp : Safe n p) : Safe (n+1) (V p) :=
  hp.step 1 1 (fun x B _ h _ => by
    rw [Int.one_mul, Int.one_mul]
    have g := Int.add_le_add_left h B
    rw [Int.add_right_neg] at g
    exact g)

theorem Safe.square (hp : Safe n p) (a c : Int) :
    Safe (n+2) (lin a c (lin a c p)) :=
  ⟨len_lin a c (len_lin a c hp.1), fun x B hb hl hr => by
    rw [e_lin _ _ _ _ _ _ (len_lin a c hp.1), e_lin _ _ _ _ _ _ hp.1, ← Int.mul_assoc]
    apply Int.mul_nonneg _ (hp.2 x B hb hl hr)
    cases Int.le_total 0 (a*B+c*x) with
    | inl h => exact Int.mul_nonneg h h
    | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h⟩

def squares (rs : List (Int × Int)) (p : Poly) : Poly :=
  match rs with
  | [] => p
  | (a,c)::r => lin a c (lin a c (squares r p))

theorem Safe.squares (hp : Safe n p) (rs : List (Int × Int)) :
    Safe (n+2*rs.length) (_root_.squares rs p) := by
  induction rs with
  | nil => exact hp
  | cons r rs ih =>
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc]
    exact ih.square r.1 r.2

/- The residual is a + U (b + e V + U (c + g V)). -/
structure Cert where
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  g : Nat
  endpoint : Bool
  roots : List (Int × Int)
  weights : List Int

def residual (s : Cert) :=
  plus (pad (pad (pad [s.a])))
    (U (plus (pad (plus (pad [s.b]) (V [s.e]))) (U (plus (pad [s.c]) (V [s.g])))))

def positivePart (s : Cert) :=
  squares s.roots (if s.endpoint then V (residual s) else pad (residual s))

-- Common homogenizing degree, allowing zero leading terms.
def deg (s : Cert) := 4 + 2*s.roots.length + 1

theorem partSafe (s : Cert) : Safe (4+2*s.roots.length) (positivePart s) := by
  have h (a : Nat) := constantSafe a (Int.natCast_nonneg a)
  have hr : Safe 3 (residual s) :=
    (h s.a).pad.pad.pad.add ((((h s.b).pad.add (h s.e).v).pad.add
      (((h s.c).pad.add (h s.g).v).u)).u)
  apply Safe.squares
  split
  · exact hr.v
  · exact hr.pad

def factored (s : Cert) := lin (-1) 2 (positivePart s)

theorem factorSign (s : Cert) (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B (deg s) (factored s) ≤ 0 := by
  unfold deg factored
  rw [e_lin _ _ _ _ _ _ (partSafe s).1, Int.neg_mul, Int.one_mul]
  apply Int.mul_nonpos_of_nonpos_of_nonneg _ ((partSafe s).2 x B hb hl hr)
  have h := Int.add_le_add_left hr (-B)
  rw [Int.add_left_neg] at h
  exact h

/- Q_k = (d-2)(d-1)...(d+k-3) P_k. The recurrence is the
   normalized Gegenbauer recurrence after clearing these denominators. -/
def denom (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (d-2+k) * denom d k

theorem denomPos (d : Nat) (hd : 2 < d) (k : Nat) : 0 < denom d k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.add_pos_left (Nat.sub_pos_of_lt hd) k) ih

def Q (d : Nat) : Nat → Poly
  | 0 => [1]
  | 1 => [0, (d-2 : Nat)]
  | k+2 => plus (0::sc (↑(2*k+d : Nat)) (Q d (k+1)))
                 (sc (-↑((k+1)*(d-2+k) : Nat)) (Q d k))

def combo (d : Nat) : Nat → List Int → Poly
  | _, [] => []
  | k, w::ws => plus (sc w (Q d k)) (combo d (k+1) ws)

theorem strongInd {motive : Nat → Prop} (k : Nat)
    (ind : ∀ n, (∀ i, i < n → motive i) → motive n) : motive k := by
  have aux (n : Nat) : ∀ i, i < n → motive i := by
    induction n with
    | zero => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ n ih =>
      intro i hi
      exact ind i fun j hj => ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))
  exact ind k (aux k)


theorem qLength (d k : Nat) : (Q d k).length ≤ k+1 := by
  induction k using strongInd with
  | ind k ih =>
    match k with
    | 0 => exact Nat.le_refl _
    | 1 => exact Nat.le_refl _
    | k+2 =>
      rw [Q]
      apply len_plus
      · rw [List.length_cons, len_sc]
        exact Nat.succ_le_succ (ih (k+1) (Nat.lt_succ_self _))
      · rw [len_sc]
        exact Nat.le_succ_of_le (Nat.le_succ_of_le (ih k (Nat.lt_succ_of_lt (Nat.lt_succ_self _))))

theorem qNorm (d : Nat) (hd : 2 ≤ d) (k m : Nat) (hm : k ≤ m) :
    E 1 1 m (Q d k) = (denom d k : Int) := by
  induction k using strongInd generalizing m with
  | ind k ih =>
    match k with
    | 0 => cases m <;> simp [Q, E, e_nil, denom, Int.one_pow]
    | 1 =>
      cases m with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hm)
      | succ m => cases m <;> simp [Q, E, e_nil, denom, Int.one_pow]
    | k+2 =>
      cases m with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hm)
      | succ m =>
        have hk := Nat.le_of_succ_le_succ hm
        have h : 2*k+d = (d-2+(k+1)) + (k+1) := by
          rw [Nat.two_mul, Nat.add_comm (k+k), ← Nat.add_assoc, ← Nat.add_assoc (d-2) k 1, Nat.add_right_comm (d-2) k 1,
              Nat.add_right_comm (d-2+1) k (k+1), ← Nat.add_assoc (d-2+1) k 1, Nat.add_right_comm (d-2+1) k 1,
              Nat.add_assoc (d-2) 1 1, Nat.sub_add_cancel hd, Nat.add_assoc]
        rw [Q, e_plus, E, Int.zero_mul, Int.zero_add, Int.one_mul, e_sc, e_sc,
          ih (k+1) (Nat.lt_succ_self _) m hk,
          ih k (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (m+1)
            (Nat.le_succ_of_le (Nat.le_of_succ_le hk)), h]
        change _ = (↑((d-2+(k+1))*denom d (k+1)) : Int)
        rw [Int.natCast_add (d-2+(k+1)), Int.add_mul, Int.neg_mul,
            Int.natCast_mul (k+1), Int.mul_assoc (↑(k+1) : Int),
            ← Int.natCast_mul (d-2+k), Int.add_assoc]
        change _ + ((↑(k+1) : Int) * ↑(denom d (k+1)) + -((↑(k+1) : Int) * ↑(denom d (k+1)))) = _
        rw [Int.add_right_neg, Int.add_zero, Int.natCast_mul]

theorem comboPos (d : Nat) (hd : 2 ≤ d) (m k : Nat) (ws : List Int)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hl : k+ws.length ≤ m+1) :
    0 ≤ E 1 1 m (combo d k ws) := by
  induction ws generalizing k with
  | nil => rw [combo, e_nil]; exact Int.le_refl _
  | cons a ws ih =>
    rw [List.length_cons, ← Nat.add_assoc] at hl
    have hk := Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_succ_le_succ hl)
    rw [combo, e_plus, e_sc, qNorm d hd k m hk]
    apply Int.add_nonneg (Int.mul_nonneg (hw a (.head _)) (Int.natCast_nonneg _))
    apply ih (k+1) (fun w h => hw w (.tail _ h))
    rw [Nat.add_right_comm]
    exact hl

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m+1, f => total m f + f m

theorem t_const (m : Nat) (a : Int) : total m (fun _ => a) = (m:Int)*a := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem t_add (m : Nat) (f g : Nat → Int) :
    total m (fun i => f i + g i) = total m f + total m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [total, ih]
    rw [Int.add_assoc, Int.add_left_comm (total m g), Int.add_assoc]

theorem t_mul (m : Nat) (a : Int) (f : Nat → Int) :
    total m (fun i => a * f i) = a * total m f := by
  induction m with
  | zero => simp [total]
  | succ m ih => simp only [total, ih, Int.mul_add]

theorem t_le (m : Nat) (f g : Nat → Int) (h : ∀ i, i < m → f i ≤ g i) :
    total m f ≤ total m g := by
  induction m with
  | zero => exact Int.le_refl _
  | succ m ih => exact Int.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h m (Nat.lt_succ_self m))

theorem single (m i : Nat) (a : Int) (hi : i < m) :
    total m (fun j => if i = j then a else 0) = a := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    rw [total]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inr h => rw [ih h, ite_eq_right (Nat.ne_of_lt h), Int.add_zero]
    | inl h =>
      subst i
      rw [ite_eq_left rfl]
      have hz : total m (fun j => if m = j then a else 0) = 0 := by
        have aux (k : Nat) (hk : k ≤ m) : total k (fun j => if m = j then a else 0) = 0 := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [total, ih (Nat.le_of_succ_le hk), ite_eq_right (Nat.ne_of_gt hk), Int.add_zero]
        exact aux m (Nat.le_refl m)
      rw [hz, Int.zero_add]

structure Code (N : Nat) where
  B : Int
  pos : 0 < B
  G : Nat → Nat → Int
  diag : ∀ i, i < N → G i i = B
  off : ∀ i j, i < N → j < N → i ≠ j → -B ≤ G i j ∧ 2*G i j ≤ B

variable {N : Nat}

def mass (C : Code N) (m : Nat) (p : Poly) :=
  total N fun i => total N fun j => E (C.G i j) C.B m p

theorem t_eq (m : Nat) {f g : Nat → Int} (h : ∀ i, f i = g i) :
    total m f = total m g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [total, total, ih, h]

theorem mass_const (C : Code N) (m : Nat) (p : Poly) (a : Int)
    (h : ∀ x, E x C.B m p = a) : mass C m p = (N:Int) * ((N:Int) * a) := by
  rw [← t_const, ← t_const]
  exact t_eq N fun _ => t_eq N fun _ => h _

theorem mass_plus (C : Code N) (m : Nat) (p q : Poly) :
    mass C m (plus p q) = mass C m p + mass C m q := by
  unfold mass
  rw [← t_add]
  apply t_eq
  intro i
  rw [← t_add]
  exact t_eq N fun _ => e_plus ..

theorem mass_sc (C : Code N) (m : Nat) (a : Int) (p : Poly) :
    mass C m (sc a p) = a * mass C m p := by
  unfold mass
  rw [← t_mul]
  apply t_eq
  intro i
  rw [← t_mul]
  exact t_eq N fun _ => e_sc ..

/- Each moment is tested at its own degree. Homogenization to a larger
   common degree multiplies it by a positive power of B. -/
def PD (C : Code N) (d m : Nat) := ∀ k, 1 ≤ k → k ≤ m → 0 ≤ mass C k (Q d k)

theorem raiseMass (C : Code N) (p : Poly) (k m : Nat) (hp : p.length ≤ k+1)
    (h : 0 ≤ mass C k p) (hm : k ≤ m) : 0 ≤ mass C m p := by
  induction hm with
  | refl => exact h
  | @step m le ih =>
    have he : mass C (m+1) p = C.B * mass C m p := by
      unfold mass
      rw [← t_mul]
      apply t_eq
      intro i
      rw [← t_mul]
      exact t_eq N fun _ => e_up _ _ _ _ (Nat.le_trans hp (Nat.succ_le_succ le))
    rw [he]
    exact Int.mul_nonneg (Int.le_of_lt C.pos) ih

theorem tailPos (C : Code N) (d m l : Nat) (pd : PD C d l) (lm : l ≤ m) (ws : List Int)
    (hw : ∀ w ∈ ws, 0 ≤ w) (k : Nat) (hk : 1 ≤ k) (hl : k+ws.length ≤ l+1) :
    0 ≤ mass C m (combo d k ws) := by
  induction ws generalizing k with
  | nil =>
    rw [combo, mass_const C m [] 0 (fun _ => e_nil ..), Int.mul_zero, Int.mul_zero]
    exact Int.le_refl _
  | cons a ws ih =>
    rw [List.length_cons, ← Nat.add_assoc] at hl
    have hl' := Nat.le_of_succ_le_succ hl
    rw [combo, mass_plus, mass_sc]
    apply Int.add_nonneg
    · have kl : k ≤ l := Nat.le_trans (Nat.le_add_right ..) hl'
      exact Int.mul_nonneg (hw a (.head _))
        (raiseMass C _ k m (qLength d k) (pd k hk kl) (Nat.le_trans kl lm))
    · apply ih (fun w h => hw w (.tail _ h)) (k+1) (Nat.le_succ_of_le hk)
      rw [Nat.add_right_comm]
      exact hl

theorem upperMass (C : Code N) (m : Nat) (p : Poly)
    (sign : ∀ x B : Int, 0 < B → -B ≤ x → 2*x ≤ B → E x B m p ≤ 0) :
    mass C m p ≤ (N:Int) * (E 1 1 m p * C.B^m) := by
  rw [← e_diag, ← t_const]
  apply t_le
  intro i hi
  conv => rhs; rw [← single N i (E C.B C.B m p) hi]
  apply t_le
  intro j hj
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, C.diag i hi]
    exact Int.le_refl _
  · rw [ite_eq_right h]
    have a := C.off i j hi hj h
    exact sign _ _ C.pos a.1 a.2

/- Delsarte reduction. The positive constant coefficient contributes
   N^2 a B^m. Nonconstant terms contribute nonnegative mass by PD.
   The diagonal upper bound is N f(1) B^m. -/
theorem master (C : Code N) (d m : Nat) (hd : 2 < d)
    (a : Int) (ws : List Int) (pd : PD C d ws.length) (ha : 0 < a) (hw : ∀ w ∈ ws, 0 ≤ w)
    (hl : ws.length ≤ m) (p : Poly) (idp : p = combo d 0 (a::ws))
    (sign : ∀ x B : Int, 0 < B → -B ≤ x → 2*x ≤ B → E x B m p ≤ 0)
    : (N:Int)*a ≤ E 1 1 m p := by
  cases Nat.eq_zero_or_pos N with
  | inl hz =>
    rw [hz, Int.natCast_zero, Int.zero_mul, idp]
    apply comboPos d (Nat.le_of_lt hd)
    · intro w h
      cases h with
      | head => exact Int.le_of_lt ha
      | tail _ hw' => exact hw _ hw'
    · rw [Nat.zero_add, List.length_cons]; exact Nat.succ_le_succ hl
  | inr hn =>
    have h := upperMass C m p sign
    have lo := tailPos C d m ws.length pd hl ws hw 1 (Nat.le_refl _) (by rw [Nat.add_comm]; exact Nat.le_refl _)
    have eq : mass C m p = (N:Int) * ((N:Int) * (a * C.B^m)) + mass C m (combo d 1 ws) := by
      rw [idp, combo, mass_plus]
      have hc (x : Int) : E x C.B m (sc a (Q d 0)) = a * C.B^m := by
        cases m <;> simp [sc, Q, E, e_nil]
      rw [mass_const C m _ _ hc]
    rw [eq] at h
    have t := Int.le_trans (Int.le_add_of_nonneg_right lo) h
    have u := Int.le_of_mul_le_mul_left t (Int.natCast_pos.mpr hn)
    rw [← Int.mul_assoc] at u
    exact Int.le_of_mul_le_mul_right u (Int.pow_pos C.pos)


theorem floorBound (N L : Nat) (a z : Int) (ha : 0 < a)
    (h : (N:Int)*a ≤ z) (hz : z < ((L:Int)+1)*a) : N ≤ L := by
  apply Nat.le_of_not_lt
  intro hL
  have g : ((L.succ : Nat):Int) ≤ (N:Int) := Int.ofNat_le.mpr hL
  rw [Int.natCast_succ] at g
  exact Int.not_lt_of_ge (Int.le_trans (Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt ha)) h) hz

def okWeights : List Int → Prop
  | [] => True
  | a::ws => 0 ≤ a ∧ okWeights ws

theorem okAll (ws : List Int) (h : okWeights ws) : ∀ w ∈ ws, 0 ≤ w := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons w ws ih =>
    intro a ha
    cases ha with
    | head => exact h.1
    | tail _ hm => exact ih h.2 a hm

def Cert.first (s : Cert) := s.weights.headD 0
def Cert.rest (s : Cert) := s.weights.tail

def value (s : Cert) := E 1 1 (deg s) (factored s)

/- Padding the coefficient list by zeros keeps evaluation unchanged. -/
def padded (m : Nat) (p : Poly) := plus p (sc 0 (List.replicate (m+1) 0))

theorem e_pad (m : Nat) (p : Poly) (x B : Int) :
    E x B m (padded m p) = E x B m p := by
  rw [padded, e_plus, e_sc, Int.zero_mul, Int.add_zero]

theorem lowerDegree (x B : Int) (hb : 0 < B) (p : Poly) (n m : Nat)
    (hp : p.length ≤ n+1) (h : n ≤ m) (hs : E x B m p ≤ 0) : E x B n p ≤ 0 := by
  induction h with
  | refl => exact hs
  | @step m le ih =>
    apply ih
    apply Int.le_of_mul_le_mul_left _ hb
    rw [Int.mul_zero, ← e_up x B m p (Nat.le_trans hp (Nat.succ_le_succ le))]
    exact hs

theorem certSign (s : Cert) (d n : Nat)
    (idp : factored s = padded (deg s) (combo d 0 s.weights))
    (hp : (combo d 0 s.weights).length ≤ n+1) (h : n ≤ deg s)
    (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B n (combo d 0 s.weights) ≤ 0 := by
  have g := factorSign s x B hb hl hr
  rw [idp, e_pad] at g
  exact lowerDegree x B hb _ n (deg s) hp h g

theorem certified (C : Code N) (d L : Nat) (s : Cert) (hd : 2 < d)
    (pd : PD C d s.rest.length) (hw : s.weights = s.first::s.rest)
    (ha : 0 < s.first) (ok : okWeights s.rest) (hl : s.rest.length ≤ deg s)
    (idp : factored s = padded (deg s) (combo d 0 s.weights))
    (hL : value s < ((L:Int)+1)*s.first) : N ≤ L := by
  have eq (x B : Int) : E x B (deg s) (factored s) = E x B (deg s) (combo d 0 s.weights) := by
    rw [idp, e_pad]
  apply floorBound N L s.first (value s) ha _ hL
  rw [value, eq]
  apply master C d (deg s) hd s.first s.rest pd ha (okAll s.rest ok) hl _ (by rw [hw])
  intro x B hb l r
  rw [← eq]
  exact factorSign s x B hb l r

/- In each certificate the last list contains the multipliers of Q_k,
   starting at k = 0. Multiply each by denom d k for the normalized basis.
   The root pair (a,c) contributes (a+c*t)^2. The outer factor is 2*t-1.
   The first two certificates therefore equal 161280*8*f_8 and
   670442572800*2048*f_24 respectively, up to homogenization. -/
def cert8 : Cert :=
  ⟨161280, 0, 0, 0, 0,
   true, [(1, 2), (0, 1)],
   [12096, 16128, 7200, 1872, 266, 24, 1]⟩

theorem expansion8 :
    factored cert8 = padded (deg cert8) (combo 8 0 cert8.weights) := by decide +kernel

theorem ratio8 : value cert8 = 240 * 12096 := by decide +kernel

theorem sign8 (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B 6 (combo 8 0 cert8.weights) ≤ 0 :=
  certSign cert8 8 6 expansion8 (by decide +kernel) (by decide) x B hb hl hr

theorem kissing8 (C : Code N) (pd : PD C 8 6) : N ≤ 240 := by
  apply certified C 8 240 cert8 (by decide) pd rfl
  · decide
  · repeat first | apply And.intro | exact True.intro | decide
  · decide
  · exact expansion8
  · decide +kernel

def cert24 : Cert :=
  ⟨670442572800, 0, 0, 0, 0,
   true, [(1, 2), (1, 4), (0, 1), (-1, 4)],
   [13814064000, 15069888000, 5281848000, 1249668000, 177677550, 20068560, 1508495, 93960, 3800,
    120, 2]⟩

theorem expansion24 :
    factored cert24 = padded (deg cert24) (combo 24 0 cert24.weights) := by decide +kernel

theorem ratio24 : value cert24 = 196560 * 13814064000 := by decide +kernel

theorem sign24 (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B 10 (combo 24 0 cert24.weights) ≤ 0 :=
  certSign cert24 24 10 expansion24 (by decide +kernel) (by decide) x B hb hl hr

theorem kissing24 (C : Code N) (pd : PD C 24 10) : N ≤ 196560 := by
  apply certified C 24 196560 cert24 (by decide) pd rfl
  · decide
  · repeat first | apply And.intro | exact True.intro | decide
  · decide
  · exact expansion24
  · decide +kernel

def cert3 : Cert :=
  ⟨3959972986627599964879403547, 4962422783798863335579627000, 2185604384898895535074500000, 0, 0,
   true, [(179, 200), (239, 500), (191, 1000)],
   [20010665567812911810376837279416696314461791, 54170483672245077722573063937428716352332467,
    35280042981407734093182939839441044401228618, 10449388024163055485052888342431488265825760,
    1558003405963503593700335216927965027932000, 100317600773282075552796990237935832000000, 0, 0,
    67498753997283473224120800000000000000, 7574257391967198056000000000000000000,
    267054507686116800000000000000000000]⟩

theorem expansion3 :
    factored cert3 = padded (deg cert3) (combo 3 0 cert3.weights) := by decide +kernel

theorem sign3 (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B 10 (combo 3 0 cert3.weights) ≤ 0 :=
  certSign cert3 3 10 expansion3 (by decide +kernel) (by decide) x B hb hl hr

theorem kissing3 (C : Code N) (pd : PD C 3 10) : N ≤ 13 := by
  apply certified C 3 13 cert3 (by decide) pd rfl
  · decide
  · repeat first | apply And.intro | exact True.intro | decide
  · decide
  · exact expansion3
  · decide +kernel

def cert4 : Cert :=
  ⟨3053263353302934954, 3009985503952896000, 1217623228416000000, 0, 0,
   false, [(207, 250), (409, 1000), (8585497, 65536000)],
   [112380097875951082539590038203064025951055816, 203299792757378810514853446197629365594100434,
    114530525481819712396488638833608356584580625, 32956445521188686220581545245497432887734375,
    4701422379044777532136488471987866425781250, 360973696879942279234511433335266992187500,
    2178215315978224320000000000000000, 0, 0, 14073748835532800000000000000000000000]⟩

theorem expansion4 :
    factored cert4 = padded (deg cert4) (combo 4 0 cert4.weights) := by decide +kernel

theorem sign4 (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B 9 (combo 4 0 cert4.weights) ≤ 0 :=
  certSign cert4 4 9 expansion4 (by decide +kernel) (by decide) x B hb hl hr

theorem kissing4 (C : Code N) (pd : PD C 4 9) : N ≤ 25 := by
  apply certified C 4 25 cert4 (by decide) pd rfl
  · decide
  · repeat first | apply And.intro | exact True.intro | decide
  · decide
  · exact expansion4
  · decide +kernel

def cert5 : Cert :=
  ⟨231200917836785354131526853, 180960821246963412591136200, 80882306585846814198150000, 35389867903048058400000000, 17694933951524029200000000,
   false, [(773, 1000), (11, 25), (11, 125)],
   [155677674736008259732532361207346607808, 235831633926302241036145606837119922728,
    122420147598974236385237459743745898300, 33927465379854196889398183058529988500,
    4617615067985684761790064603439696875, 365231468914272437837743822267968750, 0, 0, 0,
    11978013076490156250000000000000, 100544438750000000000000000000]⟩

theorem expansion5 :
    factored cert5 = padded (deg cert5) (combo 5 0 cert5.weights) := by decide +kernel

theorem sign5 (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B 10 (combo 5 0 cert5.weights) ≤ 0 :=
  certSign cert5 5 10 expansion5 (by decide +kernel) (by decide) x B hb hl hr

theorem kissing5 (C : Code N) (pd : PD C 5 10) : N ≤ 46 := by
  apply certified C 5 46 cert5 (by decide) pd rfl
  · decide
  · repeat first | apply And.intro | exact True.intro | decide
  · decide
  · exact expansion5
  · decide +kernel

def cert6 : Cert :=
  ⟨3360374918143264834722, 983070594508406544000, 715545933299788500000, 1725544374246000000000, 862772187123000000000,
   false, [(707, 1000), (413, 1000), (57, 1000)],
   [107553056070689679137141867349299309982, 150765339604290591385418168196928962009,
    73415465213994319800331260867118383000, 20016576838500744868455077716549500000,
    2606486711275631236117252397175000000, 214640400130561557478848178125000000, 0, 0, 0,
    6253588398294677734375000000000, 168861424560546875000000000000]⟩

theorem expansion6 :
    factored cert6 = padded (deg cert6) (combo 6 0 cert6.weights) := by decide +kernel

theorem sign6 (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B 10 (combo 6 0 cert6.weights) ≤ 0 :=
  certSign cert6 6 10 expansion6 (by decide +kernel) (by decide) x B hb hl hr

theorem kissing6 (C : Code N) (pd : PD C 6 10) : N ≤ 82 := by
  apply certified C 6 82 cert6 (by decide) pd rfl
  · decide
  · repeat first | apply And.intro | exact True.intro | decide
  · decide
  · exact expansion6
  · decide +kernel

def cert7 : Cert :=
  ⟨5042574055093861921635, 5270812947728876047500, 2356196036698566562500, 0, 0,
   true, [(157, 250), (109, 250), (11, 500)],
   [169270250346627369773690650368167775, 208561786360712748472055504149579023,
    99433967803230091216483905274672578, 25679368682379328873342320233145000,
    3728640303950023310842553332500000, 320792880540155784135765468750000,
    11983727494415196715682812500000, 0, 0, 2223100044921875000000000000,
    174628027343750000000000000]⟩

theorem expansion7 :
    factored cert7 = padded (deg cert7) (combo 7 0 cert7.weights) := by decide +kernel

theorem sign7 (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B 10 (combo 7 0 cert7.weights) ≤ 0 :=
  certSign cert7 7 10 expansion7 (by decide +kernel) (by decide) x B hb hl hr

theorem kissing7 (C : Code N) (pd : PD C 7 10) : N ≤ 140 := by
  apply certified C 7 140 cert7 (by decide) pd rfl
  · decide
  · repeat first | apply And.intro | exact True.intro | decide
  · decide
  · exact expansion7
  · decide +kernel

def cert9 : Cert :=
  ⟨87760997804734522260993, 77722867138318409007000, 30906291737079383625000, 0, 0,
   false, [(921, 1000), (14, 25), (44, 125), (-9, 200)],
   [629972884178475359119652431357285913307, 670335384476220012386355184917599920698,
    296927044038803399145473700318792690450, 73512311705526258103494331860807960000,
    11176351515948690988502315836452609375, 1077490311761810436368134448164218750,
    62508689434226214085771265625000000, 1744683342490951599668203125000000, 0, 0,
    150007687850000000000000000000, 6786965625000000000000000000]⟩

theorem expansion9 :
    factored cert9 = padded (deg cert9) (combo 9 0 cert9.weights) := by decide +kernel

theorem sign9 (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B 11 (combo 9 0 cert9.weights) ≤ 0 :=
  certSign cert9 9 11 expansion9 (by decide +kernel) (by decide) x B hb hl hr

theorem kissing9 (C : Code N) (pd : PD C 9 11) : N ≤ 380 := by
  apply certified C 9 380 cert9 (by decide) pd rfl
  · decide
  · repeat first | apply And.intro | exact True.intro | decide
  · decide
  · exact expansion9
  · decide +kernel

def cert10 : Cert :=
  ⟨1654791278562308050164, 1534083280818536448000, 609420425822208000000, 0, 0,
   false, [(381, 500), (221, 500), (127, 500), (-2578167, 32768000)],
   [177156231844837542151554140964677760352692723751116,
    179181888861221052577958880993212319684945502798821,
    76230105033991085044103032254176467304862022087800,
    18676116967434539019086422054932704506657303818750,
    2827358668533213512681323811657676787717509375000,
    283547689642758553393822139308564030478466796875,
    17275591093238027944543956834781531933593750000, 626205180544812575900957139153657531738281250,
    179111658124924980000000000000000000, 0, 0, 2748779069440000000000000000000000000000]⟩

theorem expansion10 :
    factored cert10 = padded (deg cert10) (combo 10 0 cert10.weights) := by decide +kernel

theorem sign10 (x B : Int) (hb : 0 < B) (hl : -B ≤ x) (hr : 2*x ≤ B) :
    E x B 11 (combo 10 0 cert10.weights) ≤ 0 :=
  certSign cert10 10 11 expansion10 (by decide +kernel) (by decide) x B hb hl hr

theorem kissing10 (C : Code N) (pd : PD C 10 11) : N ≤ 595 := by
  apply certified C 10 595 cert10 (by decide) pd rfl
  · decide
  · repeat first | apply And.intro | exact True.intro | decide
  · decide
  · exact expansion10
  · decide +kernel

/- Kernel dependency audit for every theorem above. -/
/-- info: 'e_nil' does not depend on any axioms -/
#guard_msgs in #print axioms e_nil
/-- info: 'e_plus' depends on axioms: [propext] -/
#guard_msgs in #print axioms e_plus
/-- info: 'e_sc' depends on axioms: [propext] -/
#guard_msgs in #print axioms e_sc
/-- info: 'e_up' depends on axioms: [propext] -/
#guard_msgs in #print axioms e_up
/-- info: 'e_lin' depends on axioms: [propext] -/
#guard_msgs in #print axioms e_lin
/-- info: 'e_diag' depends on axioms: [propext] -/
#guard_msgs in #print axioms e_diag
/-- info: 'len_sc' depends on axioms: [propext] -/
#guard_msgs in #print axioms len_sc
/-- info: 'len_plus' does not depend on any axioms -/
#guard_msgs in #print axioms len_plus
/-- info: 'len_lin' depends on axioms: [propext] -/
#guard_msgs in #print axioms len_lin
/-- info: 'constantSafe' does not depend on any axioms -/
#guard_msgs in #print axioms constantSafe
/-- info: 'Safe.add' depends on axioms: [propext] -/
#guard_msgs in #print axioms Safe.add
/-- info: 'Safe.step' depends on axioms: [propext] -/
#guard_msgs in #print axioms Safe.step
/-- info: 'Safe.pad' depends on axioms: [propext] -/
#guard_msgs in #print axioms Safe.pad
/-- info: 'Safe.u' depends on axioms: [propext] -/
#guard_msgs in #print axioms Safe.u
/-- info: 'Safe.v' depends on axioms: [propext] -/
#guard_msgs in #print axioms Safe.v
/-- info: 'Safe.square' depends on axioms: [propext] -/
#guard_msgs in #print axioms Safe.square
/-- info: 'Safe.squares' depends on axioms: [propext] -/
#guard_msgs in #print axioms Safe.squares
/-- info: 'partSafe' depends on axioms: [propext] -/
#guard_msgs in #print axioms partSafe
/-- info: 'factorSign' depends on axioms: [propext] -/
#guard_msgs in #print axioms factorSign
/-- info: 'denomPos' depends on axioms: [propext] -/
#guard_msgs in #print axioms denomPos
/-- info: 'strongInd' does not depend on any axioms -/
#guard_msgs in #print axioms strongInd
/-- info: 'qLength' depends on axioms: [propext] -/
#guard_msgs in #print axioms qLength
/-- info: 'qNorm' depends on axioms: [propext] -/
#guard_msgs in #print axioms qNorm
/-- info: 'comboPos' depends on axioms: [propext] -/
#guard_msgs in #print axioms comboPos
/-- info: 't_const' depends on axioms: [propext] -/
#guard_msgs in #print axioms t_const
/-- info: 't_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms t_add
/-- info: 't_mul' depends on axioms: [propext] -/
#guard_msgs in #print axioms t_mul
/-- info: 't_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms t_le
/-- info: 'single' depends on axioms: [propext] -/
#guard_msgs in #print axioms single
/-- info: 't_eq' does not depend on any axioms -/
#guard_msgs in #print axioms t_eq
/-- info: 'mass_const' depends on axioms: [propext] -/
#guard_msgs in #print axioms mass_const
/-- info: 'mass_plus' depends on axioms: [propext] -/
#guard_msgs in #print axioms mass_plus
/-- info: 'mass_sc' depends on axioms: [propext] -/
#guard_msgs in #print axioms mass_sc
/-- info: 'raiseMass' depends on axioms: [propext] -/
#guard_msgs in #print axioms raiseMass
/-- info: 'tailPos' depends on axioms: [propext] -/
#guard_msgs in #print axioms tailPos
/-- info: 'upperMass' depends on axioms: [propext] -/
#guard_msgs in #print axioms upperMass
/-- info: 'master' depends on axioms: [propext] -/
#guard_msgs in #print axioms master
/-- info: 'floorBound' depends on axioms: [propext] -/
#guard_msgs in #print axioms floorBound
/-- info: 'okAll' does not depend on any axioms -/
#guard_msgs in #print axioms okAll
/-- info: 'e_pad' depends on axioms: [propext] -/
#guard_msgs in #print axioms e_pad
/-- info: 'certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms certified
/-- info: 'expansion8' does not depend on any axioms -/
#guard_msgs in #print axioms expansion8
/-- info: 'ratio8' does not depend on any axioms -/
#guard_msgs in #print axioms ratio8
/-- info: 'kissing8' depends on axioms: [propext] -/
#guard_msgs in #print axioms kissing8
/-- info: 'expansion24' does not depend on any axioms -/
#guard_msgs in #print axioms expansion24
/-- info: 'ratio24' does not depend on any axioms -/
#guard_msgs in #print axioms ratio24
/-- info: 'kissing24' depends on axioms: [propext] -/
#guard_msgs in #print axioms kissing24
/-- info: 'expansion3' does not depend on any axioms -/
#guard_msgs in #print axioms expansion3
/-- info: 'kissing3' depends on axioms: [propext] -/
#guard_msgs in #print axioms kissing3
/-- info: 'expansion4' does not depend on any axioms -/
#guard_msgs in #print axioms expansion4
/-- info: 'kissing4' depends on axioms: [propext] -/
#guard_msgs in #print axioms kissing4
/-- info: 'expansion5' does not depend on any axioms -/
#guard_msgs in #print axioms expansion5
/-- info: 'kissing5' depends on axioms: [propext] -/
#guard_msgs in #print axioms kissing5
/-- info: 'expansion6' does not depend on any axioms -/
#guard_msgs in #print axioms expansion6
/-- info: 'kissing6' depends on axioms: [propext] -/
#guard_msgs in #print axioms kissing6
/-- info: 'expansion7' does not depend on any axioms -/
#guard_msgs in #print axioms expansion7
/-- info: 'kissing7' depends on axioms: [propext] -/
#guard_msgs in #print axioms kissing7
/-- info: 'expansion9' does not depend on any axioms -/
#guard_msgs in #print axioms expansion9
/-- info: 'kissing9' depends on axioms: [propext] -/
#guard_msgs in #print axioms kissing9
/-- info: 'expansion10' does not depend on any axioms -/
#guard_msgs in #print axioms expansion10
/-- info: 'kissing10' depends on axioms: [propext] -/
#guard_msgs in #print axioms kissing10
/-- info: 'lowerDegree' depends on axioms: [propext] -/
#guard_msgs in #print axioms lowerDegree
/-- info: 'certSign' depends on axioms: [propext] -/
#guard_msgs in #print axioms certSign
/-- info: 'sign8' depends on axioms: [propext] -/
#guard_msgs in #print axioms sign8
/-- info: 'sign24' depends on axioms: [propext] -/
#guard_msgs in #print axioms sign24
/-- info: 'sign3' depends on axioms: [propext] -/
#guard_msgs in #print axioms sign3
/-- info: 'sign4' depends on axioms: [propext] -/
#guard_msgs in #print axioms sign4
/-- info: 'sign5' depends on axioms: [propext] -/
#guard_msgs in #print axioms sign5
/-- info: 'sign6' depends on axioms: [propext] -/
#guard_msgs in #print axioms sign6
/-- info: 'sign7' depends on axioms: [propext] -/
#guard_msgs in #print axioms sign7
/-- info: 'sign9' depends on axioms: [propext] -/
#guard_msgs in #print axioms sign9
/-- info: 'sign10' depends on axioms: [propext] -/
#guard_msgs in #print axioms sign10
