import Defect.Core
namespace Defect
def inside (r : L) (b : Nat) := r.filter b.testBit
def outside (r : L) (b : Nat) := r.filter (fun i => !b.testBit i)
theorem splitDeg (r : L) (b x : Nat) :
    deg r x = deg (inside r b) x + deg (outside r b) x :=
  List.countP_eq_countP_filter_add r _ _
theorem inLen (r : L) (b : Nat) : (inside r b).length = deg r b :=
  List.countP_eq_length_filter.symm
theorem outLen (r : L) (b : Nat) :
    (outside r b).length + deg r b = r.length := by
  unfold outside deg
  induction r with
  | nil => rfl
  | cons i is ih =>
    cases p : b.testBit i <;> simp [p] <;> omega

structure Part (r x : L) : Prop where
  nd : x.Nodup
  sub : x ⊆ r
def Apart (x y : L) := ∀ i ∈ x, i ∉ y
theorem parts {r : L} (nd : r.Nodup) (b : Nat) :
    Part r (inside r b) ∧ Part r (outside r b) ∧ Apart (inside r b) (outside r b) := by
  refine ⟨⟨nd.filter _,fun _ hi => (List.mem_filter.mp hi).1⟩,⟨nd.filter _,fun _ hi => (List.mem_filter.mp hi).1⟩,?_⟩
  intro i hi hj
  simp [inside,outside] at hi hj
  simp_all

theorem strip {s b : Nat} {a x : L} (h : free 1 s x (b::a) = true)
    (p : ∀ i ∈ x, b.testBit i = true) : free 0 s x a = true := by
  induction s generalizing x a with
  | zero => simp [free] at *; omega
  | succ s ih =>
    apply List.all_eq_true.mpr
    intro i hi
    have z := link h i hi
    apply ih
    · simpa [hit,p i hi] using z
    · intro j hj; exact p j (List.mem_of_mem_erase hj)

theorem overlap {r a : L} {b : Nat} (nd : r.Nodup)
    (h : free 1 3 r (b::a) = true) (x : Nat) (hx : x ∈ a) :
    deg (inside r b) x ≤ 2 := by
  have p := (parts nd b).1
  have u := restrict h p.nd p.sub
  have v := strip u (fun _ hi => (List.mem_filter.mp hi).2)
  have t := capacity v
  rw [move hx, Nat.mul_zero] at t
  simp only [iter,up,Nat.mul_one] at t
  by_cases q : deg (inside r b) x ≤ 2
  · exact q
  have z : 0 < deg (inside r b) x *
      ((deg (inside r b) x - 1)*(deg (inside r b) x - 1 - 1)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  omega

theorem along {x a : L} {f : Weight} {v : Nat}
    (h : ∀ i ∈ x, sum (hit a i) f ≤ v) :
    sum a (fun b => deg x b * f b) ≤ x.length * v := by
  have p := sumBound h
  rw [exchange x a (fun _ => f)] at p
  simpa only [indicator] using p

theorem twice {x a : L} {f : Weight} {v : Nat}
    (h : ∀ i ∈ x, ∀ j ∈ x.erase i, sum (hit (hit a i) j) f ≤ v) :
    sum a (fun b => deg x b * ((deg x b-1)*f b)) ≤ x.length * ((x.length-1)*v) := by
  have p : ∀ i ∈ x, sum (hit a i) (fun b => (deg x b-1)*f b) ≤ (x.length-1)*v := by
    intro i hi
    have z := along (h i hi)
    rw [List.length_erase_of_mem hi] at z
    refine Nat.le_trans (Nat.le_of_eq (sumCong ?_)) z
    intro b hb
    rw [peel hi (List.mem_filter.mp hb).2]; simp
  exact along p

theorem rem {r y : L} {i : Nat} (p : Part r y) (h : i ∉ y) :
    Part (r.erase i) y := by
  refine ⟨p.nd,?_⟩
  intro j hj
  by_cases hi : i ∈ r
  · have t := (List.perm_cons_erase hi).mem_iff.mp (p.sub hj)
    exact (List.mem_cons.mp t).resolve_left (by intro e; subst j; contradiction)
  rw [List.erase_of_not_mem hi]; exact p.sub hj

theorem twoGroups {r x y a : L} (h : free 1 3 r a = true)
    (p : Part r x) (q : Part r y) (dis : Apart x y) :
    sum a (fun b => deg x b * ((deg x b-1)*deg y b)) ≤ x.length*((x.length-1)*y.length) ∧
    sum a (fun b => deg x b * ((deg x b-1)*(deg y b/2))) ≤ x.length*((x.length-1)*(y.length/2)) := by
  have cap : ∀ i ∈ x, ∀ j ∈ x.erase i, score y (hit (hit a i) j) id ≤ y.length := by
    intro i hi j hj
    obtain ⟨ne,m⟩ := p.nd.mem_erase_iff.mp hj
    have pj : j ∈ r.erase i := by
      have v := (List.perm_cons_erase (p.sub hi)).mem_iff.mp (p.sub m)
      exact (List.mem_cons.mp v).resolve_left ne
    have w := rem (rem q (dis i hi)) (dis j m)
    have t := single (restrict (link (link h i (p.sub hi)) j pj) w.nd w.sub)
    simpa using t
  refine ⟨twice (f:=deg y) cap, twice (f:=fun b => deg y b/2) ?_⟩
  intro i hi j hj
  have hh : ∀ bs : L, 2 * sum bs (fun b => deg y b/2) ≤ score y bs id := by
    intro bs; induction bs with
    | nil => simp
    | cons b bs ih => simp only [sm,sc,id_eq]; omega
  have z := hh (hit (hit a i) j)
  have v := cap i hi j hj
  omega

theorem threeGroups {r x y z a : L} (h : free 1 3 r a = true)
    (p : Part r x) (q : Part r y) (w : Part r z)
    (d : Apart x y) (e : Apart x z) (f : Apart y z) :
    sum a (fun b => deg x b * (deg y b*deg z b)) ≤ x.length*(y.length*z.length) := by
  apply along (f:=fun b => deg y b*deg z b)
  intro i hi
  apply along (f:=deg z)
  intro j hj
  have pj := (rem q (d i hi)).sub hj
  have wz := rem (rem w (e i hi)) (f j hj)
  have t := single (restrict (link (link h i (p.sub hi)) j pj) wz.nd wz.sub)
  rw [Nat.mul_one] at t
  exact t
end Defect

namespace Defect
set_option maxHeartbeats 3000000
theorem largePivot {a : L} {b : Nat} (h : free 1 3 R (b::a) = true)
    (big : 6 ≤ deg R b) :
    deg R b + ones R a ≤ 3*a.length + 26 := by
  let x := inside R b
  let y := outside R b
  obtain ⟨px,py,dis⟩ := parts (r:=R) List.nodup_range b
  have lx : x.length = deg R b := inLen _ _
  have ly : y.length + deg R b = 10 := outLen _ _
  have c := (twoGroups (remove h) py px (fun i hi j => dis i j hi)).1
  have v := capacity (restrict (remove h) py.nd py.sub)
  change score y a f₃ ≤ fall y.length 3 * 1 at v
  change sum a (fun z => deg y z * ((deg y z-1)*deg x z)) ≤
    y.length*((y.length-1)*x.length) at c
  have tab : ∀ u : Fin 3, ∀ w : Fin 5,
      12*(u.val+w.val) ≤ 36 + 3*(w.val*((w.val-1)*u.val)) + f₃ w.val := by decide
  have term : 12*ones R a ≤ 36*a.length +
      3*sum a (fun z => deg y z * ((deg y z-1)*deg x z)) + score y a f₃ := by
    have u : ∀ z ∈ a, deg x z ≤ 2 := overlap List.nodup_range h
    unfold ones
    clear h c v
    induction a with
    | nil => simp
    | cons z zs ih =>
      have g := ih (fun i hi => u i (by simp [hi]))
      have w := deg_le y z
      have t := tab ⟨deg x z,by have := u z (by simp); omega⟩ ⟨deg y z,by omega⟩
      dsimp only at t
      have k : deg R z = deg x z + deg y z := splitDeg R b z
      simp only [sc,sm,id_eq,List.length_cons]; omega
  have prior : ∀ w : Fin 5, 12*(10-w.val) +
      3*(w.val*((w.val-1)*(10-w.val))) + fall w.val 3 ≤ 312 := by decide
  have t := prior ⟨y.length,by omega⟩
  dsimp only at t
  rw [show 10-y.length = x.length by omega] at t
  omega

theorem noOutside {a : L} {b : Nat} (h : free 1 3 R (b::a) = true)
    (size : deg R b = 5)
    (lim : ∀ z ∈ a, deg (inside R b) z = 0 → deg (outside R b) z ≤ 3) :
    ones R a ≤ 3*a.length + 23 ∧ 26*ones R a ≤ 86*a.length + 440 := by
  let x := inside R b
  let y := outside R b
  obtain ⟨px,py,dis⟩ := parts (r:=R) List.nodup_range b
  have lx : x.length = 5 := (inLen _ _).trans size
  have ly : y.length = 5 := by have p : y.length + deg R b = 10 := outLen _ _; omega
  have c := (twoGroups (remove h) py px (fun i hi j => dis i j hi)).1
  have v := (twoGroups (remove h) px py dis).2
  change sum a (fun z => deg y z * ((deg y z-1)*deg x z)) ≤
    y.length*((y.length-1)*x.length) at c
  change sum a (fun z => deg x z * ((deg x z-1)*(deg y z/2))) ≤
    x.length*((x.length-1)*(y.length/2)) at v
  rw [lx,ly] at c v
  have tab : ∀ u : Fin 3, ∀ w : Fin 6, (u.val = 0 → w.val ≤ 3) →
      6*(u.val+w.val) ≤ 18 + w.val*((w.val-1)*u.val) + u.val*((u.val-1)*(w.val/2)) ∧
      78*(u.val+w.val) ≤ 258 + 9*(w.val*((w.val-1)*u.val)) + 9*(u.val*((u.val-1)*(w.val/2))) + f₃ w.val := by decide
  have extra := capacity (restrict (remove h) py.nd py.sub)
  change score y a f₃ ≤ fall y.length 3 * 1 at extra
  rw [ly,show fall 5 3 = 60 by decide] at extra
  have term : 6*ones R a ≤ 18*a.length +
      sum a (fun z => deg y z * ((deg y z-1)*deg x z)) +
      sum a (fun z => deg x z * ((deg x z-1)*(deg y z/2))) ∧
      78*ones R a ≤ 258*a.length +
      9*sum a (fun z => deg y z * ((deg y z-1)*deg x z)) +
      9*sum a (fun z => deg x z * ((deg x z-1)*(deg y z/2))) + score y a f₃ := by
    have u : ∀ z ∈ a, deg x z ≤ 2 := overlap List.nodup_range h
    unfold ones
    clear h c v extra
    induction a with
    | nil => simp
    | cons z zs ih =>
      have g := ih (fun i hi => lim i (by simp [hi])) (fun i hi => u i (by simp [hi]))
      have w := deg_le y z
      have t := tab ⟨deg x z,by have := u z (by simp); omega⟩
         ⟨deg y z,by omega⟩ (lim z (by simp))
      dsimp only at t
      have k : deg R z = deg x z + deg y z := splitDeg R b z
      simp only [sc,sm,id_eq,List.length_cons]; omega
  omega
end Defect
