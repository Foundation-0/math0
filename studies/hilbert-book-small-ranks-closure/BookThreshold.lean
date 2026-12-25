import BookSpectrum

namespace SmallBook
set_option maxHeartbeats 1800000

private theorem ratio (r w : Int) (hr : 42 ≤ r) (hs : (w-2)^2 ≤ 1000000*r) :
    1000000*(2*w+3000)^2 ≤ 2999900*(1999999*r+999999) := by
  -- Tangency at the integer part of 1000 times the square root of 42.
  have := Int.sq_nonneg (w-2-6480)
  grind

private theorem sqrt_interval (n : Nat) :
    ((n.sqrt:Int))^2 ≤ n ∧ (n:Int) ≤ ((n.sqrt:Int)+1)^2 := by
  have a := Int.ofNat_le.mpr (Nat.sqrt_le n)
  have b := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt n)
  simp only [Int.natCast_mul, Int.natCast_succ] at a b
  constructor <;> grind

private theorem root_bounds (r : Nat) (hr : 42 ≤ r) :
    2 ≤ root r ∧ root r ≤ 1002*r ∧
    (root r-2)^2 ≤ 1000000*r ∧ 1000000*r ≤ (root r-1)^2 := by
  obtain ⟨a,b⟩ := sqrt_interval (1000000*r)
  rw [Int.natCast_mul] at a b
  have he : ((1000000:Nat):Int) = 1000000 := rfl
  rw [he] at a b
  have h : 42 ≤ (r:Int) := by omega
  have pos := Int.natCast_nonneg (Nat.sqrt (1000000*r))
  have h1 := Int.mul_nonneg (Int.natCast_nonneg r) (show 0 ≤ (r:Int)-2 by omega)
  unfold root
  refine ⟨by omega, ?_, by grind, by grind⟩
  apply Int.le_of_not_gt
  intro bad
  have p := up (show 0 ≤ 1000*(r:Int) by omega)
    (show 1000*(r:Int) ≤ (Nat.sqrt (1000000*r):Int) by omega)
  grind

private theorem large_bounds (r w : Int) (hr : 42 ≤ r)
    (hw : 2 ≤ w) (hw' : w ≤ 1002*r)
    (hs : (w-2)^2 ≤ 1000000*r) (ht : 1000000*r ≤ (w-1)^2) :
    let Y := 10000000000000*r^6
    bounds 2 r 3 (2*r+3) (w*Y) (1000*Y) (10000000000*r^4) 1000000 := by
  intro Y
  have p : 1 ≤ r^5 := Int.pow_pos (by omega)
  have pr : 0 ≤ r := by omega
  have p5 : 0 ≤ r^5 := by omega
  have p6 := scale (show 1 ≤ r by omega) p5
  have rp := scale p pr
  have q : 1 ≤ r^6 := by grind
  have q' : 0 ≤ r^6 := by omega
  have g := scale hw q'
  have g' := scale hw' q'
  have g'' := scale hw' p5
  have g3 := scale (show 1 ≤ r by omega) (Int.pow_nonneg (m := 7) pr)
  have ky : 0 < Y := by unfold Y; omega
  have pos := Int.mul_pos (show 0 < w by omega) ky
  have syst : 1000000*r*(1000*Y+10000000000*r^4*r)^2 ≤ (1000*(w*Y))^2 := by
    have aux := scale ht (Int.sq_nonneg (1000*Y+10000000000*r^4*r))
    have lo := Int.mul_nonneg (show 0 ≤ w-1 by omega)
      (show 0 ≤ 1000*Y+10000000000*r^4*r by grind)
    have hi : (w-1)*(1000*Y+10000000000*r^4*r) ≤ 1000*(w*Y) := by
      unfold Y
      grind
    have := up lo hi
    grind
  have small : w*(16*r^5+4) ≤ 100*Y := by unfold Y; grind
  have reserve : 2999900*Y^2 ≤ surplus r 3 (w*Y) (1000*Y) := by
    have := scale small (Int.le_of_lt ky)
    unfold surplus
    grind
  have y2 : 0 < Y^2 := by have := Int.mul_pos ky ky; grind
  have rr := scale (ratio r w hr hs) (Int.le_of_lt y2)
  have cap := scale reserve (show 0 ≤ 1999999*r+999999 by omega)
  refine ⟨pos, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · unfold Y; grind
  · have := Int.pow_nonneg (m := 4) pr; omega
  · unfold Y; grind
  · grind
  · unfold Y; grind
  · unfold Y; grind
  · omega
  · grind

theorem book_tail_upper (r : Nat) (hr : 42 ≤ r) :
    success 2 r 1 0 (2*r+3) := by
  obtain ⟨a,b,c,d⟩ := root_bounds r hr
  have p := large_bounds r (root r) (by omega) a b c d
  refine ⟨by omega, ?_⟩
  have he : ((2*r+3 : Nat):Int) = 2*(r:Int)+3 := by omega
  have hd : radius r = root r * (10000000000000*(r:Int)^6) := by unfold radius; grind
  have hc : center r = 1000 * (10000000000000*(r:Int)^6) := by unfold center; grind
  rw [hd,hc,he]
  exact p

theorem book_tail (r : Nat) (hr : 42 ≤ r) : Sharp 2 r (2*r+3) := by
  refine ⟨⟨_,_,construct (book_tail_upper r hr)⟩, ?_⟩
  intro n feas
  have hpos := Int.natCast_nonneg r
  have hsq := Int.mul_nonneg hpos (show 0 ≤ (r:Int)-3 by omega)
  have hc := Int.pow_nonneg (m := 3) hpos
  have he : ((2*r+2 : Nat):Int) = 2*(r:Int)+2 := by omega
  have p := exclude 2 r (2*r+2) (2*r) 2 ((r:Int)^2-r) r 1 (by omega)
    (by omega) (by decide) (by grind) (by grind) (by omega) (by grind)
    (by rw [he]; unfold cost; grind) feas
  omega

theorem book_spectrum (r : Nat) (hr : 1 ≤ r) : Sharp 2 r (bookCount r) := by
  by_cases h : r ≤ 41
  · exact book_exceptions r hr h
  · have he : bookCount r = 2*r+3 := by
      simp [bookCount, show ¬r ≤ 10 by omega, show r ≠ 11 by omega,
        show ¬r ≤ 14 by omega, show ¬r ≤ 19 by omega, h]
    rw [he]
    exact book_tail r (by omega)

theorem last_centered_exception : Sharp 0 36 76 := centered_spectrum 36 (by decide) (by decide)
theorem last_book_exception : Sharp 2 41 86 := book_spectrum 41 (by decide)

#print axioms book_spectrum
#print axioms last_centered_exception
#print axioms last_book_exception

end SmallBook
