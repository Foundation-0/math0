/-!
Exact GF(2) CSS orthogonality, syndrome linearity, stabilizer coset invariance,
decoder residual kernel membership, and logical-parity invariance in Pure-Init Lean 4.
-/

namespace QldpcBposdCert.CssSyndromeSoundness

/-- Bitwise XOR of two equal-length binary vectors. -/
def xorVec : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (xor a b) :: xorVec as bs

/-- GF(2) inner product of two binary vectors. -/
def dotBool : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => xor (and a b) (dotBool as bs)

/-- Matrix-vector product H * e over GF(2), where H is a list of row vectors. -/
def syndrome (H : List (List Bool)) (e : List Bool) : List Bool :=
  match H with
  | [] => []
  | r :: rs => dotBool r e :: syndrome rs e

/-- All-zero binary vector of length m. -/
def zeroVec : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeroVec n

/-- Membership in the GF(2) row space of a generator list G (vectors of length n). -/
inductive InRowSpace (n : Nat) (G : List (List Bool)) : List Bool → Prop where
  | zero : InRowSpace n G (zeroVec n)
  | addRow (g c : List Bool) : g ∈ G → InRowSpace n G c → InRowSpace n G (xorVec g c)

/-- CSS orthogonality: every X-check row is orthogonal to every Z-check row over GF(2). -/
def CssOrthogonal (Hx Hz : List (List Bool)) : Prop :=
  ∀ rx, rx ∈ Hx → ∀ rz, rz ∈ Hz → dotBool rx rz = false

theorem bxor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem bxor_false_right (a : Bool) : xor a false = a := by
  cases a <;> rfl

theorem bxor_false_left (a : Bool) : xor false a = a := by
  cases a <;> rfl

theorem bxor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem bxor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem band_bxor_right (a b c : Bool) : and a (xor b c) = xor (and a b) (and a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem dotBool_zeroVec_right : ∀ (r : List Bool) (n : Nat), dotBool r (zeroVec n) = false
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: rs, n + 1 => by
      simp [dotBool, zeroVec, dotBool_zeroVec_right rs n]

theorem dotBool_xor_right :
    ∀ (r e c : List Bool), e.length = c.length →
      dotBool r (xorVec e c) = xor (dotBool r e) (dotBool r c)
  | [], [], [], _ => rfl
  | [], _ :: _, _ :: _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | a :: rs, b :: es, d :: cs, hlen => by
      have hsub : es.length = cs.length := Nat.succ.inj hlen
      have ih := dotBool_xor_right rs es cs hsub
      simp only [xorVec, dotBool, ih, band_bxor_right]
      cases a <;> cases b <;> cases d <;> cases dotBool rs es <;> cases dotBool rs cs <;> rfl

theorem syndrome_xor_linear :
    ∀ (H : List (List Bool)) (e c : List Bool), e.length = c.length →
      syndrome H (xorVec e c) = xorVec (syndrome H e) (syndrome H c)
  | [], _, _, _ => rfl
  | r :: rs, e, c, hlen => by
      simp [syndrome, xorVec, dotBool_xor_right r e c hlen, syndrome_xor_linear rs e c hlen]

theorem xorVec_self_zero :
    ∀ (v : List Bool), xorVec v v = zeroVec v.length
  | [] => rfl
  | a :: as => by
      simp [xorVec, zeroVec, xorVec_self_zero as]

theorem xorVec_false_right :
    ∀ (v : List Bool) (n : Nat), v.length = n → xorVec v (zeroVec n) = v
  | [], 0, _ => rfl
  | a :: as, n + 1, h => by
      have hs : as.length = n := Nat.succ.inj h
      simp [xorVec, zeroVec, xorVec_false_right as n hs]

theorem syndrome_length : ∀ (H : List (List Bool)) (e : List Bool), (syndrome H e).length = H.length
  | [], _ => rfl
  | _ :: rs, e => by simp [syndrome, syndrome_length rs e]

theorem xorVec_length :
    ∀ (u v : List Bool), u.length = v.length → (xorVec u v).length = u.length
  | [], [], _ => rfl
  | _ :: us, _ :: vs, h => by
      have hs : us.length = vs.length := Nat.succ.inj h
      simp [xorVec, xorVec_length us vs hs]

theorem zeroVec_length : ∀ (n : Nat), (zeroVec n).length = n
  | 0 => rfl
  | n + 1 => by simp [zeroVec, zeroVec_length n]

theorem inRowSpace_length {n : Nat} {G : List (List Bool)}
    (hG : ∀ g, g ∈ G → g.length = n) :
    ∀ {c : List Bool}, InRowSpace n G c → c.length = n
  | _, .zero => zeroVec_length n
  | _, .addRow g c hg hc => by
      have h1 : g.length = n := hG g hg
      have h2 : c.length = n := inRowSpace_length hG hc
      have hlen : g.length = c.length := Eq.trans h1 h2.symm
      rw [xorVec_length g c hlen, h1]

theorem dotBool_inRowSpace_zero {n : Nat} {G : List (List Bool)} {r : List Bool}
    (hG : ∀ g, g ∈ G → g.length = n)
    (horth : ∀ g, g ∈ G → dotBool r g = false) :
    ∀ {c : List Bool}, InRowSpace n G c → dotBool r c = false
  | _, .zero => dotBool_zeroVec_right r n
  | _, .addRow g c hg hc => by
      have h1 : g.length = n := hG g hg
      have h2 : c.length = n := inRowSpace_length hG hc
      rw [dotBool_xor_right r g c (Eq.trans h1 h2.symm)]
      rw [horth g hg, dotBool_inRowSpace_zero hG horth hc]
      rfl

theorem syndrome_inRowSpace_zero {n : Nat} {Hx Hz : List (List Bool)}
    (hHz : ∀ rz, rz ∈ Hz → rz.length = n)
    (horth : CssOrthogonal Hx Hz)
    {c : List Bool} (hc : InRowSpace n Hz c) :
    syndrome Hx c = zeroVec Hx.length := by
  induction Hx with
  | nil => rfl
  | cons rx rs ih =>
      have hrx : ∀ rz, rz ∈ Hz → dotBool rx rz = false :=
        fun rz hrz => horth rx (List.Mem.head rs) rz hrz
      have hrs : CssOrthogonal rs Hz :=
        fun r hr rz hrz => horth r (List.Mem.tail rx hr) rz hrz
      simp only [syndrome, zeroVec, List.length]
      rw [dotBool_inRowSpace_zero hHz hrx hc, ih hrs]

/-- Main CSS theorem 1: adding any Z-stabilizer c ∈ im(H_Z^T) leaves H_X syndrome invariant. -/
theorem css_syndrome_invariance {n : Nat} {Hx Hz : List (List Bool)}
    (hHz : ∀ rz, rz ∈ Hz → rz.length = n)
    (horth : CssOrthogonal Hx Hz)
    {e c : List Bool} (he : e.length = n) (hc : InRowSpace n Hz c) :
    syndrome Hx (xorVec e c) = syndrome Hx e := by
  have hclen : c.length = n := inRowSpace_length hHz hc
  rw [syndrome_xor_linear Hx e c (Eq.trans he hclen.symm)]
  rw [syndrome_inRowSpace_zero hHz horth hc]
  exact xorVec_false_right (syndrome Hx e) Hx.length (syndrome_length Hx e)

/-- Main CSS theorem 2: any syndrome-matching correction e_hat puts residual (e ⊕ e_hat) in ker(H). -/
theorem residual_in_kernel_of_valid_decode {H : List (List Bool)} {e e_hat : List Bool}
    (hlen : e.length = e_hat.length)
    (hsyn : syndrome H e_hat = syndrome H e) :
    syndrome H (xorVec e e_hat) = zeroVec H.length := by
  rw [syndrome_xor_linear H e e_hat hlen, hsyn, xorVec_self_zero, syndrome_length]

/-- Main CSS theorem 3: logical parity ⟨L, e⟩ is invariant across stabilizer cosets e ⊕ im(H_Z^T). -/
theorem logical_parity_stabilizer_invariant {n : Nat} {Hz : List (List Bool)} {L e c : List Bool}
    (hHz : ∀ rz, rz ∈ Hz → rz.length = n)
    (hcomm : ∀ rz, rz ∈ Hz → dotBool L rz = false)
    (he : e.length = n) (hc : InRowSpace n Hz c) :
    dotBool L (xorVec e c) = dotBool L e := by
  have hclen : c.length = n := inRowSpace_length hHz hc
  rw [dotBool_xor_right L e c (Eq.trans he hclen.symm)]
  rw [dotBool_inRowSpace_zero hHz hcomm hc, bxor_false_right]

/-- Exact integer figure-of-merit (kd^2/n) comparisons against IBM Gross [[144,12,12]] (12). -/
theorem fom_champions_and_null_exact :
    (12 * 18 * 18 * 144 > 12 * 12 * 12 * 288) ∧
    (10 * 18 * 18 * 144 > 12 * 12 * 12 * 252) ∧
    (12 * 15 * 15 * 144 > 12 * 12 * 12 * 180) ∧
    (18 * 14 * 14 * 144 > 12 * 12 * 12 * 192) ∧
    (12 * 12 * 12 * 144 > 12 * 6 * 6 * 144) := by
  decide

end QldpcBposdCert.CssSyndromeSoundness
