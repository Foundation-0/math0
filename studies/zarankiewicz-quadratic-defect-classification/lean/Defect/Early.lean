import Defect.Split
import Defect.Design
namespace Defect
theorem separate {a : L} {b c : Nat} (h : free 1 3 R (b::c::a) = true)
    (size : deg R b = 5) (out : deg (inside R b) c = 0)
    (large : deg (outside R b) c ≥ 4) :
    deg R c + ones R a ≤ 3*a.length + 26 ∧
    2*(deg R c + ones R a) ≤ 7*a.length + 32 := by
  let x := inside R b
  let u := outside R b
  let y := inside u c
  let z := outside u c
  obtain ⟨px,pu,dis⟩ := parts (r:=R) List.nodup_range b
  have lx : x.length = 5 := (inLen _ _).trans size
  have lu : u.length = 5 := by have p : u.length + deg R b = 10 := outLen _ _; omega
  obtain ⟨py,pz,dy⟩ := parts (r:=u) pu.nd c
  have ly : y.length = deg R c := by rw [show y.length = _ from inLen u c,splitDeg R b c,out,Nat.zero_add]
  have ly' : 4 ≤ y.length := by rw [show y.length = _ from inLen u c]; exact large
  have lz : z.length + y.length = 5 := by rw [show y.length = _ from inLen u c,← lu]; exact outLen _ _
  have q : Part R y := ⟨py.nd,fun _ hi => pu.sub (py.sub hi)⟩
  have w : Part R z := ⟨pz.nd,fun _ hi => pu.sub (pz.sub hi)⟩
  have d : Apart x y := fun i hi hj => dis i hi (py.sub hj)
  have e : Apart x z := fun i hi hj => dis i hi (pz.sub hj)
  have pair := (twoGroups (remove (remove h)) q px (fun i hi hj => d i hj hi)).2
  have triple := threeGroups (remove (remove h)) px q w d e dy
  change sum a (fun t => deg y t * ((deg y t-1)*(deg x t/2))) ≤
    y.length*((y.length-1)*(x.length/2)) at pair
  change sum a (fun t => deg x t * (deg y t * deg z t)) ≤
    x.length*(y.length*z.length) at triple
  have tab : ∀ i j : Fin 3, ∀ k : Fin 2,
    2*(i.val+j.val+k.val) ≤ 6 + j.val*((j.val-1)*(i.val/2)) + i.val*(j.val*k.val) ∧
    4*(i.val+j.val+k.val) ≤ 14 + j.val*((j.val-1)*(i.val/2)) +
      i.val*(j.val*k.val) := by decide
  have term : 2*ones R a ≤ 6*a.length +
      sum a (fun t => deg y t * ((deg y t-1)*(deg x t/2))) +
      sum a (fun t => deg x t * (deg y t * deg z t)) ∧
      4*ones R a ≤ 14*a.length +
      sum a (fun t => deg y t * ((deg y t-1)*(deg x t/2))) +
      sum a (fun t => deg x t * (deg y t * deg z t)) := by
    have f : ∀ t ∈ a, deg x t ≤ 2 :=
      fun t ht => overlap List.nodup_range h t (by simp [ht])
    have g : ∀ t ∈ a, deg y t ≤ 2 :=
      overlap pu.nd (restrict (remove h) pu.nd pu.sub)
    clear h pair triple
    unfold ones
    induction a with
    | nil => simp
    | cons t ts ih =>
      have m := ih (fun i hi => f i (by simp [hi])) (fun i hi => g i (by simp [hi]))
      have j := tab ⟨deg x t, Nat.lt_succ_of_le (f t (by simp))⟩
         ⟨deg y t, Nat.lt_succ_of_le (g t (by simp))⟩
         ⟨deg z t,by have := deg_le z t; omega⟩
      dsimp only at j
      have k : deg R t = deg x t + deg u t := splitDeg R b t
      have v : deg u t = deg y t + deg z t := splitDeg u c t
      simp only [sc,sm,id_eq,List.length_cons]; omega
  rw [lx] at pair triple
  rcases (show y.length = 4 ∨ y.length = 5 by omega) with k|k
  · rw [k,show z.length = 1 by omega] at triple
    rw [k] at pair; omega
  · rw [k,show z.length = 0 by omega] at triple
    rw [k] at pair; omega

theorem envelope {a : L} (h : free 1 3 R a = true) :
    ones R a ≤ 4*a.length ∨ ones R a ≤ 3*a.length+25 ∧
      (ones R a ≤ 3*a.length+23 ∨ 26*ones R a ≤ 86*a.length+484 ∨ 2*ones R a ≤ 7*a.length+28) := by
  by_cases big : ∃ b ∈ a, 5 ≤ deg R b
  · right
    obtain ⟨b,hb,db⟩ := big
    have hf := transfer h (List.perm_cons_erase hb)
    unfold ones
    rw [move hb,id_eq]
    have n := List.length_erase_of_mem hb
    have pos := List.length_pos_of_mem hb
    by_cases lb : 6 ≤ deg R b
    · have g := largePivot hf lb
      unfold ones at g; omega
    have size : deg R b = 5 := by omega
    by_cases extra : ∃ c ∈ a.erase b, deg (inside R b) c = 0 ∧ 4 ≤ deg (outside R b) c
    · obtain ⟨c,hc,u,v⟩ := extra
      have g := separate (transfer hf ((List.perm_cons_erase hc).cons b)) size u v
      have z := List.length_erase_of_mem hc
      have p := List.length_pos_of_mem hc
      rw [move hc,id_eq]; unfold ones at g; omega
    · have g := noOutside hf size (by
        intro c hc u
        apply Nat.le_of_not_gt
        intro v
        exact extra ⟨c,hc,u,v⟩)
      unfold ones at g; omega
  · left
    rw [Nat.mul_comm]
    apply sumBound
    intro i hi
    exact Nat.le_of_not_gt (fun t => big ⟨i,hi,t⟩)

theorem earliest : Exact 10 3 1 25 100 := by
  refine ⟨⟨early,first⟩,?_⟩
  intro a n h
  have g := envelope h
  unfold R at g; omega

theorem later {q : Nat} (pos : 1 ≤ q) (upto : q ≤ 4) {a : L} (hn : a.length + 3*q = 28)
    (h : free 1 3 R a = true) : ones R a < 4*a.length + 2*q := by
  have g := envelope h; omega
end Defect
