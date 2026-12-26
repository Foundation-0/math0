/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace WeilGramPositivity.Circle

open Lean.Grind

private theorem imageSize {A B : Type} {s : List A} {t : List B}
    (hs : s.Nodup) (ht : t.Nodup) (f : A → B)
    (inj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b)
    (onto : ∀ b, b ∈ t ↔ ∃ a ∈ s, f a = b) : s.length = t.length := by
  have hm : (s.map f).Nodup := List.pairwise_map.mpr
    (hs.imp_of_mem fun ha hb h e => h (inj _ ha _ hb e))
  have perm := (List.perm_ext_iff_of_nodup hm ht).mpr
    fun b => List.mem_map.trans (onto b).symm
  simpa using perm.length_eq

/-- Delete one orbit at a time. The half turn fixes no point. -/
private theorem quarters {A : Type} [DecidableEq A] (r : A → A)
    (four : ∀ x, r (r (r (r x))) = x)
    (s : List A) (hs : s.Nodup) (closed : ∀ x ∈ s, r x ∈ s)
    (free : ∀ x ∈ s, r (r x) ≠ x) : s.length % 4 = 0 := by
  match s with
  | [] => rfl
  | x :: xs =>
    let y := r x
    let z := r y
    let w := r z
    have hx : x ∈ x :: xs := .head _
    have hy := closed x hx
    have hz := closed y hy
    have hw := closed z hz
    have f := free x hx
    have g := free y hy
    have h : r w = x := four x
    have n₁ : y ≠ x := by unfold y; grind
    have n₂ : z ≠ y := by unfold z y; grind
    have n₃ : w ≠ z := by unfold w z y at *; grind
    have n₄ : w ≠ x := by grind
    obtain ⟨_, nd⟩ := List.nodup_cons.mp hs
    have my : y ∈ xs := (List.mem_cons.mp hy).resolve_left n₁
    have mz : z ∈ xs.erase y := nd.mem_erase_iff.mpr
      ⟨n₂, (List.mem_cons.mp hz).resolve_left f⟩
    have mw : w ∈ (xs.erase y).erase z := (nd.erase y).mem_erase_iff.mpr
      ⟨n₃, nd.mem_erase_iff.mpr ⟨g, (List.mem_cons.mp hw).resolve_left n₄⟩⟩
    let rest := ((xs.erase y).erase z).erase w
    have mem (a : A) : a ∈ rest ↔ a ≠ w ∧ a ≠ z ∧ a ≠ y ∧ a ∈ xs := by
      unfold rest
      rw [((nd.erase y).erase z).mem_erase_iff, (nd.erase y).mem_erase_iff, nd.mem_erase_iff]
    have cl : ∀ a ∈ rest, r a ∈ rest := by
      intro a ha
      obtain ⟨aw, az, ay, ax⟩ := (mem a).mp ha
      have a_ne : a ≠ x := fun e => (List.nodup_cons.mp hs).1 (e ▸ ax)
      have ra := List.mem_cons.mp (closed a (.tail _ ax))
      have inj (u v : A) (e : r u = r v) : u = v := by
        rw [← four u, ← four v, e]
      exact (mem _).mpr ⟨fun e => az (inj a z e), fun e => ay (inj a y e),
        fun e => a_ne (inj a x e), ra.resolve_left fun e => aw (inj a w (e.trans h.symm))⟩
    have len : rest.length + 4 = (x :: xs).length := by
      have := List.length_pos_of_mem mw
      unfold rest
      rw [List.length_erase_of_mem mw, List.length_erase_of_mem mz, List.length_erase_of_mem my]
      rw [List.length_erase_of_mem mz, List.length_erase_of_mem my] at this
      simp only [List.length_cons]
      omega
    have ih := quarters r four rest (((nd.erase y).erase z).erase w) cl
      (fun a ha => free a (.tail _ ((mem a).mp ha).2.2.2))
    omega
termination_by s.length
decreasing_by exact Nat.lt_of_add_one_le (show rest.length + 1 ≤ (x :: xs).length by omega)

variable {F : Type} [CommRing F] [DecidableEq F]

/-- A complete enumeration without repetitions, and cancellation in the field. -/
structure Table (F : Type) [CommRing F] where
  elems : List F
  nd : elems.Nodup
  all : ∀ a, a ∈ elems
  cancel : ∀ a b c : F, a ≠ 0 → a*b = a*c → b = c

variable (T : Table F)

def points : List (F × F) :=
  (T.elems.flatMap fun x => T.elems.map fun y => (x,y)).filter
    fun (x,y) => x*x + y*y == 1

theorem mem_points (x y : F) : (x,y) ∈ points T ↔ x*x + y*y = 1 := by
  simp [points, T.all]

theorem points_nd : (points T).Nodup := by
  apply List.Nodup.sublist List.filter_sublist
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact T.nd.imp fun h e => h (congrArg Prod.snd e)
  · apply T.nd.imp
    intro a b h x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact fun e => h (congrArg Prod.fst e)

private def divide (a b : F) := (T.elems.find? fun x => b*x == a).getD 0

private theorem div_spec (a b : F) (hb : b ≠ 0) : b * divide T a b = a := by
  have ex : a ∈ T.elems.map (b * ·) := by
    have nd : (T.elems.map (b * ·)).Nodup :=
      List.pairwise_map.mpr (T.nd.imp fun h e => h (T.cancel b _ _ hb e))
    apply Decidable.byContradiction
    intro h
    have := (List.nodup_cons.mpr ⟨h, nd⟩).length_le_of_subset
      (show a :: T.elems.map (b * ·) ⊆ T.elems from fun _ _ => T.all _)
    simp at this
    omega
  obtain ⟨x, hx, he⟩ := List.mem_map.mp ex
  unfold divide
  cases e : T.elems.find? (fun x => b*x == a) with
  | none => exact False.elim ((List.find?_eq_none.mp e x hx) (beq_iff_eq.mpr he))
  | some y => have hy := List.find?_some e; exact beq_iff_eq.mp hy

include T in
private theorem zero_factor {a b : F} (e : a*b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact .inl ha
  · exact .inr (T.cancel a b 0 ha (by grind))

private def project (t : F) : F × F :=
  (divide T (1-t*t) (1+t*t), divide T (2*t) (1+t*t))

private theorem coordinates (t : F) (h : 1+t*t ≠ 0) :
    (1+t*t)*(project T t).1 = 1-t*t ∧ (1+t*t)*(project T t).2 = 2*t :=
  ⟨div_spec T _ _ h, div_spec T _ _ h⟩

/-- The inverse slope is y/(1+x). -/
private theorem forward (two : (2 : F) ≠ 0) (t : F) (h : 1+t*t ≠ 0) :
    project T t ∈ points T ∧ (project T t).1 ≠ -1 ∧
    (1+(project T t).1)*t = (project T t).2 := by
  obtain ⟨e₁,e₂⟩ := coordinates T t h
  refine ⟨(mem_points T _ _).mpr ?_, ?_, T.cancel _ _ _ h ?_⟩
  · apply T.cancel _ _ _ h
    apply T.cancel _ _ _ h
    unfold project at e₁ e₂; grind
  · grind
  · grind

private theorem backward (two : (2 : F) ≠ 0) (x y : F)
    (e : x*x+y*y=1) (hx : x ≠ -1) :
    ∃ t, 1+t*t ≠ 0 ∧ project T t = (x,y) := by
  have u : 1+x ≠ 0 := by grind
  let t := divide T y (1+x)
  have ht : (1+x)*t = y := div_spec T _ _ u
  have id : (1+x)*((1+x)*(1+t*t)) = (1+x)*2 := by grind
  have v := T.cancel _ _ _ u id
  have ne : 1+t*t ≠ 0 := by grind
  obtain ⟨a,b⟩ := coordinates T t ne
  exact ⟨t, ne, Prod.ext (T.cancel _ _ _ ne (by simp only; grind))
    (T.cancel _ _ _ ne (by simp only; grind))⟩

def missing := T.elems.filter fun t => 1+t*t == 0

private theorem mem_missing (t : F) : t ∈ missing T ↔ 1+t*t = 0 := by
  simp [missing, T.all]

theorem projection_count (two : (2 : F) ≠ 0) :
    (points T).length + (missing T).length = T.elems.length + 1 := by
  let good := T.elems.filter fun t => !(1+t*t == 0)
  have mg (t : F) : t ∈ good ↔ 1+t*t ≠ 0 := by simp [good,T.all]
  let pole : F × F := (-1,0)
  have pole_mem : pole ∈ points T := (mem_points T _ _).mpr (by grind)
  have sz : good.length = ((points T).erase pole).length := by
    apply imageSize (T.nd.filter _) ((points_nd T).erase _) (project T)
    · intro a ha b hb eq
      obtain ⟨_, na, ea⟩ := forward T two a ((mg _).mp ha)
      obtain ⟨_, _, eb⟩ := forward T two b ((mg _).mp hb)
      exact T.cancel (1+(project T a).1) _ _ (by grind) (by rw [ea, eq, eb])
    · rintro ⟨x,y⟩
      rw [(points_nd T).mem_erase_iff, mem_points]
      constructor
      · rintro ⟨np, e⟩
        have hx : x ≠ -1 := by
          intro he
          have hy := zero_factor T (a := y) (b := y) (by grind)
          exact np (Prod.ext he (hy.elim id id))
        obtain ⟨t, ht, h⟩ := backward T two x y e hx
        exact ⟨t, (mg _).mpr ht, h⟩
      · rintro ⟨t,ht,eq⟩
        obtain ⟨hp, hn, _⟩ := forward T two t ((mg _).mp ht)
        rw [eq] at hp hn
        exact ⟨fun e => hn (congrArg Prod.fst e), (mem_points T x y).mp hp⟩
  have partition : (missing T ++ good).Perm T.elems := List.filter_append_perm _ _
  have len := partition.length_eq
  rw [List.length_append] at len
  rw [List.length_erase_of_mem pole_mem] at sz
  have := List.length_pos_of_mem pole_mem
  omega

theorem at_most_two : (missing T).length ≤ 2 := by
  match h : missing T with
  | [] => exact Nat.zero_le _
  | t :: ts =>
    rw [← h]
    have ht := (mem_missing T t).mp (by rw [h]; exact .head _)
    have nd : (missing T).Nodup := T.nd.filter _
    apply nd.length_le_of_subset (l₂ := [t,-t])
    intro u hu
    have he := (mem_missing T u).mp hu
    have hz := zero_factor T (a := u-t) (b := u+t) (by grind)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    grind

theorem quarter_turn (two : (2 : F) ≠ 0) : (points T).length % 4 = 0 := by
  apply quarters (fun (x,y) => (-y,x)) _ _ (points_nd T)
  · rintro ⟨x,y⟩ h
    rw [mem_points] at h ⊢
    grind
  · rintro ⟨x,y⟩ h e
    rw [mem_points] at h
    simp only [Prod.mk.injEq] at e
    have hx : x = 0 := T.cancel 2 _ _ two (by grind)
    have hy : y = 0 := T.cancel 2 _ _ two (by grind)
    grind
  · rintro ⟨x,y⟩
    simp only [Prod.mk.injEq]
    grind

def chi (n : Nat) : Int := if n%4 = 1 then 1 else if n%4 = 3 then -1 else 0

theorem chi_period (n : Nat) : chi (n+4) = chi n := by
  unfold chi
  rw [Nat.add_mod_right]

theorem odd_count (two : (2 : F) ≠ 0) (odd : T.elems.length % 2 = 1) :
    ((points T).length : Int) = T.elems.length - chi T.elems.length ∧
    ((∃ t : F, t*t = -1) ↔ T.elems.length % 4 = 1) := by
  have a := projection_count T two
  have b := at_most_two T
  have c := quarter_turn T two
  constructor
  · unfold chi
    split <;> (try split) <;> omega
  · constructor
    · rintro ⟨t,ht⟩
      have := List.length_pos_of_mem ((mem_missing T t).mpr (by grind))
      omega
    · intro h
      have hp : 0 < (missing T).length := by omega
      obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos hp
      rw [mem_missing] at ht
      exact ⟨t, by grind⟩

theorem even_count (two : (2 : F) = 0) :
    (points T).length = T.elems.length := by
  symm
  apply imageSize T.nd (points_nd T) (fun x => (x, 1-x))
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  · rintro ⟨x,y⟩
    rw [mem_points]
    have h2 (u : F) : 2*u = 0 := by rw [two]; grind
    have h := h2 (x*y-x-y+1)
    constructor
    · intro e
      have ez := zero_factor T (a := 1-x-y) (b := 1-x-y) (by grind)
      exact ⟨x, T.all _, Prod.ext rfl (by simp only; grind)⟩
    · rintro ⟨t,_,e⟩
      simp only [Prod.mk.injEq] at e
      have := h2 x
      grind

/-- The only positive divisors of a prime are one and the number itself. -/
def Prime (p : Nat) := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem cancel_prime {p : Nat} [NeZero p] (hp : Prime p)
    (a b c : Fin p) (ha : a ≠ 0) (e : a*b = a*c) : b = c := by
  have cop : Nat.Coprime p a.val := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a.val) with h|h
    · exact h
    · have d := Nat.gcd_dvd_right p a.val
      rw [h] at d
      have nz : a.val ≠ 0 := fun z => ha (Fin.ext z)
      have := Nat.le_of_dvd (by omega) d
      omega
  have z : a*(b-c) = 0 := by grind
  have d : p ∣ (b-c).val := cop.dvd_of_dvd_mul_left
    (Nat.dvd_of_mod_eq_zero (congrArg Fin.val z))
  have he : b-c = 0 := Fin.ext (Nat.eq_zero_of_dvd_of_lt d (b-c).isLt)
  grind

def residues {p : Nat} (hp : Prime p) [NeZero p] : Table (Fin p) :=
  ⟨List.finRange p, List.nodup_finRange _, List.mem_finRange, cancel_prime hp⟩

def count (p : Nat) (hp : Prime p) : Nat :=
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  (points (residues hp)).length

theorem prime_two : Prime 2 := by
  refine ⟨by decide, fun d h => ?_⟩
  have := Nat.le_of_dvd (by decide) h
  have : d ≠ 0 := by intro e; simp [e] at h
  omega

theorem binary (hp : Prime 2) : count 2 hp = 2 := by rfl

theorem odd_prime {p : Nat} [NeZero p] (hp : Prime p) (h : 2 < p) :
    (count p hp : Int) = p - chi p ∧ ((∃ t : Fin p, t*t = -1) ↔ p%4 = 1) := by
  have odd : p%2 = 1 := by
    by_cases he : p%2 = 0
    · have := hp.2 2 (Nat.dvd_of_mod_eq_zero he)
      omega
    · omega
  have two : (2 : Fin p) ≠ 0 := by
    intro e
    have he : 2 % p = 0 := congrArg Fin.val e
    rw [Nat.mod_eq_of_lt h] at he
    omega
  have len : (residues hp).elems.length = p := List.length_finRange
  have result := odd_count (residues hp) two (by rw [len]; exact odd)
  rw [len] at result
  exact result

theorem prime_count (p : Nat) (hp : Prime p) : (count p hp : Int) = p - chi p := by
  by_cases h : p = 2
  · subst p; rw [binary]; decide
  · have := hp.1
    letI : NeZero p := ⟨by omega⟩
    exact (odd_prime hp (by omega)).1

theorem split_count (p : Nat) (hp : Prime p) (h : p%4 = 1) :
    count p hp = p-1 := by
  have := prime_count p hp
  simp [chi,h] at this
  omega

theorem inert_count (p : Nat) (hp : Prime p) (h : p%4 = 3) :
    count p hp = p+1 := by
  have := prime_count p hp
  simp [chi,h] at this
  omega

theorem chi_mul (a b : Nat) : chi (a*b) = chi a * chi b := by
  have small (x : Nat) : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  unfold chi
  rw [Nat.mul_mod]
  rcases small a with h|h|h|h <;> rcases small b with g|g|g|g <;> rw [h,g] <;> decide

theorem chi_pow (p n : Nat) : chi (p^n) = chi p ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero,Int.pow_zero]; rfl
  | succ n ih => rw [Nat.pow_succ, chi_mul, ih, Int.pow_succ]

/-- Extension counts for a supplied finite field of the given size and characteristic. -/
theorem extension_count {p n : Nat} (hp : Prime p) (hn : 0 < n)
    (size : T.elems.length = p^n) (charTwo : (2 : F) = 0 ↔ p = 2) :
    ((points T).length : Int) = ↑(p^n) - chi p ^ n := by
  rw [← chi_pow, ← size]
  by_cases h : p = 2
  · rw [even_count T (charTwo.mpr h)]
    have d : 2 ∣ T.elems.length := by
      rw [size,h]; cases n with
      | zero => omega
      | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    have := Nat.mod_eq_zero_of_dvd d
    unfold chi
    split <;> (try split) <;> omega
  · have odd : p%2 = 1 := by
      by_cases e : p%2 = 0
      · have := hp.2 2 (Nat.dvd_of_mod_eq_zero e)
        omega
      · omega
    have powers (k : Nat) : p^k % 2 = 1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih,odd]
    exact (odd_count T (fun e => h (charTwo.mp e)) (by rw [size]; exact powers n)).1

/-- Coefficients of (1 - χT)/(1 - pT). -/
def localCoeff (p χ : Int) : Nat → Int
  | 0 => 1
  | k+1 => (p-χ)*p^k

theorem local_factor (p χ : Int) (n : Nat) :
    localCoeff p χ (n+1) - p*localCoeff p χ n = if n = 0 then -χ else 0 := by
  cases n <;> simp [localCoeff,Int.pow_succ] <;> grind

/-- The terms for 1 ≤ i ≤ n in the coefficient of T^(n+1) in
Z times the generating series of extension counts. -/
def convolution (N : Nat → Int) (p χ : Int) (n : Nat) :=
  ((List.range n).map fun k => N (k+1)*localCoeff p χ (n-k)).sum

private theorem convolution_step (N : Nat → Int) (p χ : Int) (n : Nat) :
    convolution N p χ (n+1) = p*convolution N p χ n + N (n+1)*(p-χ) := by
  have scale (xs : List Nat) (h : ∀ k ∈ xs, k < n) :
      (xs.map fun k => N (k+1)*localCoeff p χ (n+1-k)).sum =
        p*(xs.map fun k => N (k+1)*localCoeff p χ (n-k)).sum := by
    induction xs with
    | nil => simp
    | cons k xs ih =>
      have hk := h k (.head _)
      have e := local_factor p χ (n-k)
      rw [ite_eq_right (show n-k ≠ 0 by omega)] at e
      simp only [List.map_cons,List.sum_cons,ih (fun j hj => h j (.tail _ hj))]
      rw [Nat.succ_sub (by omega : k ≤ n)]
      grind
  unfold convolution
  rw [List.range_succ,List.map_append,List.sum_append,scale _ (fun _ hk => List.mem_range.mp hk)]
  simp [localCoeff]

/-- The logarithmic derivative identity T Z' = Z Σ N_n T^n, one coefficient
at a time. Together with Z(0) = 1 this determines the local zeta series. -/
theorem local_zeta (p : Nat) (N : Nat → Int)
    (counts : ∀ n, 0 < n → N n = ↑(p^n) - chi p ^ n) (n : Nat) :
    (n+1 : Int)*localCoeff p (chi p) (n+1) =
      N (n+1) + convolution N p (chi p) n := by
  induction n with
  | zero => rw [counts _ (by decide)]; simp [convolution,localCoeff,Int.pow_one]
  | succ n ih =>
    rw [convolution_step,counts _ (by omega),counts _ (by omega),Int.natCast_succ]
    rw [counts _ (by omega)] at ih
    simp only [localCoeff,Int.natCast_pow,Int.pow_succ] at ih ⊢
    grind

end WeilGramPositivity.Circle
