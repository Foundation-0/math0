import Init

namespace Shift

def A (k s : Nat) := k*s + s + s + 3
def N (k s : Nat) := A k (A k s) + (k*s + s + 1)

def Hit (k s n : Nat) (f : Nat → Bool) : Prop :=
  ∃ z x y w : Nat, s ≤ z ∧ s ≤ x ∧ s ≤ y ∧
    z ≠ x ∧ z ≠ y ∧ x ≠ y ∧ z < w ∧ x < w ∧ y < w ∧
    w ≤ n ∧ w = k*z + x + y ∧ f z = f x ∧ f z = f y ∧ f z = f w

theorem lower (k s : Nat) (hk : 6 ≤ k) (hs : 6 ≤ s) :
    ∃ f, ¬ Hit k s (N k s - 1) f := by
  let a := A k s
  let b := A k a
  refine ⟨fun t => decide (a ≤ t ∧ t < b), ?_⟩
  rintro ⟨z,x,y,w,hz,hx,hy,zx,zy,xy,zw,xw,yw,hw,eq,cx,cy,cw⟩
  have scale (u v : Nat) (h : u ≤ v) : k*u + (v-u) ≤ k*v := by
    have := Nat.mul_le_mul_right (v-u) hk
    have h' := Nat.mul_add k u (v-u)
    rw [Nat.add_sub_of_le h] at h'
    omega
  have low (t : Nat) (p : t ≤ z) (q : t ≤ x) (r : t ≤ y) : A k t ≤ w := by
    have := scale t z p
    unfold A
    omega
  have wa : a ≤ w := low s hz hx hy
  change w ≤ b + (k*s + s + 1) - 1 at hw
  have sz := scale s z hz
  have bz : z < b := by omega
  have bx : x < b := by omega
  have by' : y < b := by omega
  simp only [decide_eq_decide] at cx cy cw
  by_cases h : w < b
  · have : b ≤ w := low a (by omega) (by omega) (by omega)
    omega
  · have za : z < a := by omega
    have g := Nat.mul_le_mul_left k (Nat.le_of_lt za)
    unfold b a A at *
    omega

theorem clash (f : Nat → Bool) (r : Bool) (l d h e m : Nat)
    (dm : d = h*m)
    (red : ∀ t, l ≤ t → t ≤ l+d+e → f t = r →
      f (d+t) = (!r) ∧ f (d+h+t) = (!r))
    (blue : ∀ t, l ≤ t → t ≤ l+d+d+h → f t = (!r) → f (e+t) = r) :
    False := by
  have per (t : Nat) (p : l ≤ t) (q : t ≤ l+d) :
      f (d+e+t) = f t ∧ f (d+h+e+t) = f t := by
    by_cases a : f t = r
    · obtain ⟨u,v⟩ := red t p (by omega) a
      rw [show d+e+t = e+(d+t) by omega, show d+h+e+t = e+(d+h+t) by omega,a]
      exact ⟨blue _ (by omega) (by omega) u, blue _ (by omega) (by omega) v⟩
    · have b : f t = (!r) := by cases r <;> cases c : f t <;> simp_all
      have u := blue t p (by omega) b
      rw [show d+e+t = d+(e+t) by omega, show d+h+e+t = d+h+(e+t) by omega,b]
      exact red _ (by omega) (by omega) u
  have walk (i : Nat) (hi : i ≤ m) : f (l+h*i) = f l := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := Nat.mul_le_mul_left h hi
      rw [Nat.mul_succ] at a ⊢
      have u := (per (l+h*i) (by omega) (by omega)).2
      have v := (per (l+(h*i+h)) (by omega) (by omega)).1
      rw [show d+e+(l+(h*i+h)) = d+h+e+(l+h*i) by omega] at v
      exact v.symm.trans (u.trans (ih (by omega)))
  have w := walk m (by omega)
  rw [← dm, Nat.add_comm l] at w
  by_cases a : f l = r
  · have u := (red l (by omega) (by omega) a).1
    rw [w,a] at u
    cases r <;> contradiction
  · have b : f l = (!r) := by cases r <;> cases c : f l <;> simp_all
    have u := blue (d+l) (by omega) (by omega) (w.trans b)
    rw [show e+(d+l) = d+e+l by omega, (per l (by omega) (by omega)).1] at u
    exact a u

theorem upper (k s : Nat) (hk : 6 ≤ k) (hs : 6 ≤ s) (f : Nat → Bool) :
    Hit k s (N k s) f := by
  apply Classical.byContradiction
  intro bad
  have ks := Nat.mul_le_mul_right s hk
  have sk := Nat.mul_le_mul_left k hs
  have kk := Nat.mul_le_mul_right (k*s) hk
  have room : 4*(k*(s+5)+(s+5)) + 2*(s+5) + 3 + k*(2*s+4) ≤ N k s := by
    unfold N A
    simp only [Nat.mul_add, Nat.mul_left_comm k 2 s]
    omega
  have flip (z x y w : Nat) (p : s ≤ z) (q : s ≤ x) (r : s ≤ y)
      (i : z ≠ x) (j : z ≠ y) (l : x ≠ y)
      (a : w = k*z+x+y) (b : w ≤ N k s) (u : f x = f z) (v : f y = f z) :
      f w = (!f z) := by
    have g := Nat.mul_le_mul_left k p
    have gz := Nat.mul_le_mul_right z hk
    have ne : f z ≠ f w := fun e =>
      bad ⟨z,x,y,w,p,q,r,i,j,l,by omega,by omega,by omega,b,a,u.symm,v.symm,e⟩
    cases c : f z <;> cases d : f w <;> simp_all
  let t := (s+1)/2
  let a := 2*t
  have lo : s ≤ a := by unfold a t; omega
  have hi : a ≤ s+1 := by unfold a t; omega
  have solid (z x y : Nat) (p : a ≤ z) (q : z ≤ a+4)
      (r : a ≤ x) (u : y ≤ a+4) (i : z ≠ x) (j : z ≠ y)
      (gap : y = x+1 ∨ (z = a ∧ x = a+2 ∧ y = a+4))
      (cx : f x = f z) (cy : f y = f z) :
      ∀ b, s ≤ b → b ≤ 2*s+4 → f b = f z := by
    intro b sb ub
    by_cases cb : f b = f z
    · exact cb
    have nb : f b = (!f z) := by cases v : f b <;> cases w : f z <;> simp_all
    let h := y-x
    let d := k*z+x
    let g := d+y
    let e := k*b+g
    let l := g+1
    have hh : x+h = y ∧ 1 ≤ h ∧ h ≤ 2 := by unfold h; omega
    have kd := Nat.mul_le_mul_left k (show z ≤ s+5 by omega)
    have kb := Nat.mul_le_mul_left k ub
    have kz := Nat.mul_le_mul_left k (show s ≤ z by omega)
    have dg : 2*s+4 < g := by unfold g d; omega
    have lim : l+d+d+h+e ≤ N k s := by unfold l e g d; omega
    have cg : f g = (!f z) :=
      flip z x y g (by omega) (by omega) (by omega) i j (by omega) rfl
        (by unfold l at lim; omega) cx cy
    have div : ∃ m, d = h*m := by
      rcases gap with v | ⟨v,w,_⟩
      · exact ⟨d, by rw [show h = 1 by omega, Nat.one_mul]⟩
      · refine ⟨k*t+t+1, ?_⟩
        rw [show h = 2 by omega]
        unfold d
        rw [v,w]
        unfold a
        rw [Nat.mul_left_comm k 2 t]
        omega
    obtain ⟨m,dm⟩ := div
    exfalso
    apply clash f (f z) l d h e m dm
    · intro n ln un cn
      have gn : g < n := by unfold l at ln; omega
      constructor
      · exact flip z x n _ (by omega) (by omega) (by omega) i (by omega)
          (by omega) rfl (by omega) cx cn
      · exact flip z y n _ (by omega) (by omega) (by omega) j (by omega)
          (by omega) (by unfold d; omega) (by omega) cy cn
    · intro n ln un cn
      have gn : g < n := by unfold l at ln; omega
      have v := flip b g n (e+n) sb (by omega) (by omega) (by omega)
        (by omega) (by omega) rfl (by omega) (cg.trans nb.symm) (cn.trans nb.symm)
      simpa [nb] using v
  have small (b : Nat) (p : s ≤ b) (q : b ≤ 2*s+4) : f b = f s := by
    apply Classical.byContradiction
    intro ne
    have ban (z x y : Nat) (w : a ≤ z ∧ z ≤ a+4 ∧ a ≤ x ∧ y ≤ a+4 ∧
        z ≠ x ∧ z ≠ y ∧ (y = x+1 ∨ (z = a ∧ x = a+2 ∧ y = a+4))) :
        f x = f z → f y = f z → False := by
      intro u v
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := w
      have c := solid z x y h₁ h₂ h₃ h₄ h₅ h₆ h₇ u v
      exact ne ((c b p q).trans (c s (by omega) (by omega)).symm)
    have b1 := ban (a+2) a (a+1) (by omega)
    have b2 := ban (a+3) a (a+1) (by omega)
    have b3 := ban (a+4) a (a+1) (by omega)
    have b4 := ban a (a+2) (a+3) (by omega)
    have b5 := ban a (a+2) (a+4) (by omega)
    have b6 := ban a (a+3) (a+4) (by omega)
    have b7 := ban (a+3) (a+1) (a+2) (by omega)
    have b8 := ban (a+4) (a+1) (a+2) (by omega)
    have b9 := ban (a+1) (a+3) (a+4) (by omega)
    have b0 := ban (a+2) (a+3) (a+4) (by omega)
    revert b1 b2 b3 b4 b5 b6 b7 b8 b9 b0
    generalize f a = r₀, f (a+1) = r₁, f (a+2) = r₂, f (a+3) = r₃, f (a+4) = r₄
    cases r₀ <;> cases r₁ <;> cases r₂ <;> cases r₃ <;> cases r₄ <;> simp
  let u := A k s
  let v := A k u
  let d := k*s+s+1
  have eu : u = k*s+s+s+3 := rfl
  have ev : v = k*u+u+u+3 := rfl
  have en : N k s = v+d := rfl
  have ed : d = k*s+s+1 := rfl
  have mid (i : Nat) (h : i ≤ 2) : f (u+i) = (!f s) :=
    flip s (s+1) (s+2+i) _ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (small _ (by omega) (by omega)) (small _ (by omega) (by omega))
  have c0 : f u = (!f s) := mid 0 (by omega)
  have c1 := (mid 1 (by omega)).trans c0.symm
  have c2 := (mid 2 (by omega)).trans c0.symm
  have far := flip (2*s) (s+2) (2*s+4) (u+2+d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [Nat.mul_left_comm k 2 s]; omega) (by omega)
    ((small _ (by omega) (by omega)).trans (small _ (by omega) (by omega)).symm)
    ((small _ (by omega) (by omega)).trans (small _ (by omega) (by omega)).symm)
  rw [small (2*s) (by omega) (by omega), ← c0] at far
  have cv := flip u (u+1) (u+2) v (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c1 c2
  have cn := flip u (u+1) (u+2+d) (N k s) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c1 far
  rw [c0, Bool.not_not] at cv cn
  have last := flip s (s+1) v (N k s) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (small _ (by omega) (by omega)) cv
  rw [cn] at last
  cases c : f s <;> simp [c] at last

theorem formula (k s : Nat) : N k s = (k*k+5*k+5)*s+3*k+10 := by
  unfold N A
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

end Shift
