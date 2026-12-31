import Init

def Prime (p : Nat) := 1 < p ∧ ∀ {a b : Nat}, p ∣ a*b → p ∣ a ∨ p ∣ b

def Rep (n N : Nat) := ∃ x y z : Nat, 0 < x ∧ x < y ∧ y < z ∧ z ≤ N ∧
  n*(x*y+x*z+y*z) = 3*x*y*z

theorem barrier {p t N : Nat} (hp : Prime p) (hp3 : 3 < p) (ht : 2 ≤ t)
    (h₀ : ¬ p ∣ 2*t) (h₁ : ¬ p ∣ 2*t-3) (w : Rep (p*t) N) :
    p*t+p ≤ N := by
  obtain ⟨x,y,z,hx,xy,yz,hz,e⟩ := w
  apply Nat.le_of_not_lt
  intro hn
  have s : 3*(p*t) ≤ x+y+z := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt xy)
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt yz)
    have h : 3*(p*t)*(x*y+x*z+y*z) + u*u*z + v*v*x + (u+v)*(u+v)*y =
        (x+y+z)*(x*y+x*z+y*z) := by grind
    have := Nat.mul_pos hx (show 0 < y by omega)
    apply Nat.le_of_mul_le_mul_right (c := x*y+x*z+y*z) <;> omega
  have slot (a : Nat) (l : x ≤ a) (r : a ≤ z) (d : p ∣ a) :
      (a = p*t ∨ a+p = p*t) ∧ ∃ q, a = p*q ∧ (q = t ∨ q+1 = t) := by
    obtain ⟨q,rfl⟩ := d
    have lo : t < q+2 := Nat.lt_of_mul_lt_mul_left (a := p) (by
      rw [Nat.mul_add, Nat.mul_two]; omega)
    have hi : q < t+1 := Nat.lt_of_mul_lt_mul_left (a := p) (by
      rw [Nat.mul_succ]; omega)
    have h : q = t ∨ q+1 = t := by omega
    exact ⟨by grind,q,rfl,h⟩
  have nz : ¬ p ∣ z := fun d => by have := slot z (by omega) (by omega) d; omega
  have force (a b : Nat) (ha : p ∣ a) (l : x ≤ a) (r : a ≤ z)
      (eq : p*t*(a*b+a*z+b*z) = 3*a*b*z) : p ∣ b := by
    obtain ⟨_,q,rfl,hq⟩ := slot a l r ha
    have H : t*(p*q*b+p*q*z+b*z) = 3*q*b*z :=
      Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) (by grind)
    have hd : p ∣ (3*q-t)*(b*z) := by
      refine ⟨t*q*(b+z), ?_⟩
      have he : 3*q-t+t = 3*q := by omega
      grind
    rcases hp.2 hd with d | d
    · rcases hq with h | h
      · exact absurd d (by rwa [show 3*q-t = 2*t by omega])
      · exact absurd d (by rwa [show 3*q-t = 2*t-3 by omega])
    exact (hp.2 d).resolve_right nz
  have d : p ∣ 3*(x*(y*z)) := ⟨t*(x*y+x*z+y*z), by grind⟩
  have dv := (hp.2 d).resolve_left fun h => Nat.not_le_of_lt hp3 (Nat.le_of_dvd (by decide) h)
  have g : p ∣ x ∨ p ∣ y := (hp.2 dv).imp_right fun h => (hp.2 h).resolve_right nz
  have dx := g.elim id fun h => force y x h (by omega) (by omega) (by grind)
  have dy := force x y dx (by omega) (by omega) e
  have := slot x (by omega) (by omega) dx
  have := slot y (by omega) (by omega) dy
  omega

theorem sharp {p t N : Nat} (hp : Prime p) (h : 7 < p)
    (family : t+2 = p ∨ t+2 = 2*p) : Rep (p*t) N ↔ p*t+p ≤ N := by
  have ht : 2 ≤ t := by omega
  constructor
  · have gap (a : Nat) (h₀ : 0 < a) (h₁ : a ≤ 7) : ¬ p ∣ a :=
      fun d => by have := Nat.le_of_dvd h₀ d; omega
    have d : p ∣ 2*t+4 := by
      rcases family with f | f
      · exact ⟨2, by omega⟩
      · exact ⟨4, by omega⟩
    apply barrier hp (by omega) ht <;> intro u <;>
      exact gap _ (by omega) (by omega) (Nat.dvd_sub d u)
  · intro hN
    have := Nat.mul_le_mul_left p ht
    rw [Nat.mul_two] at this
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show p ≤ p*t by omega)
    rcases family with f | f
    · exact ⟨a+2,p*t,p*t+p,by omega,by omega,by omega,hN,by grind⟩
    · exact ⟨a+1,p*t,p*t+p,by omega,by omega,by omega,hN,by grind⟩
