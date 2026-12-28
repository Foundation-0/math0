import Init
namespace Identities
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- kind 0 is unrestricted, 1 symmetric and 2 skew symmetric.
-- In the last case the diagonal vanishes, even in characteristic two.
def entry (kind width i j x : Nat) : Int :=
  let a := min i j
  let b := max i j
  if kind == 0 then
    if i * width + j == x then 1 else 0
  else if kind == 1 then
    if (match a with | 0 => 0 | 1 => 3 | 2 => 5 | _ => 6) + b == x then 1 else 0
  else if a == b then 0
  else if (match a with | 0 => 0 | 1 => 2 | _ => 3) + b == x + 1 then
    if i < j then 1 else -1
  else 0

def target (m k n s : Nat) (d : Int) (i j : Nat) : List Int :=
  (List.range (m*n)).map fun q =>
    (List.range k).foldl (fun acc t =>
      acc + d * entry s k (q/n) t i * entry s n t (q%n) j) 0

theorem checked {f : Nat → Nat → List Int} {a b m k n s : Nat} {d : Int}
    (ok : ((List.range a).all fun i => (List.range b).all fun j =>
      decide (f i j = target m k n s d i j)) = true) :
    ∀ i j : Nat, i < a → j < b → f i j = target m k n s d i j := by
  intro i j hi hj
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

def f444 (i j : Nat) : List Int :=
  let a1 : Int := if i == 0 then 1 else 0
  let a2 : Int := if i == 1 then 1 else 0
  let a3 : Int := if i == 2 then 1 else 0
  let a4 : Int := if i == 3 then 1 else 0
  let a5 : Int := if i == 4 then 1 else 0
  let a6 : Int := if i == 5 then 1 else 0
  let a7 : Int := if i == 6 then 1 else 0
  let a8 : Int := if i == 7 then 1 else 0
  let a9 : Int := if i == 8 then 1 else 0
  let a10 : Int := if i == 9 then 1 else 0
  let a11 : Int := if i == 10 then 1 else 0
  let a12 : Int := if i == 11 then 1 else 0
  let a13 : Int := if i == 12 then 1 else 0
  let a14 : Int := if i == 13 then 1 else 0
  let a15 : Int := if i == 14 then 1 else 0
  let a16 : Int := if i == 15 then 1 else 0
  let a17 : Int := (a16 + (a4)) % 2
  let a18 : Int := (a17 + (a13)) % 2
  let a19 : Int := (a8 + (a4)) % 2
  let a20 : Int := (a13 + (a5)) % 2
  let a21 : Int := (a18 + (a20)) % 2
  let a22 : Int := (a21 + (a11)) % 2
  let a23 : Int := (a7 + (a3)) % 2
  let a24 : Int := (a18 + (a12)) % 2
  let a25 : Int := (a4 + (a12)) % 2
  let a26 : Int := (a20 + (a9)) % 2
  let a27 : Int := (a9 + (a1)) % 2
  let a28 : Int := (a14 + (a2)) % 2
  let a29 : Int := (a15 + (a28)) % 2
  let a30 : Int := (a3 + (a29)) % 2
  let a31 : Int := (a2 + (a29)) % 2
  let a32 : Int := (a5 + (a19)) % 2
  let a33 : Int := (a22 + (a26)) % 2
  let a34 : Int := (a11 + (a25)) % 2
  let a35 : Int := (a10 + (a25)) % 2
  let a36 : Int := (a28 + (a13)) % 2
  let a37 : Int := (a24 + (a10)) % 2
  let a38 : Int := (a13 + (a10)) % 2
  let a39 : Int := (a14 + (a10)) % 2
  let a40 : Int := (a19 + (a6)) % 2
  let a41 : Int := (a39 + (a6)) % 2
  let a42 : Int := (a38 + (a19)) % 2
  let a43 : Int := (a41 + (a42)) % 2
  let a44 : Int := (a6 + (a23)) % 2
  let a45 : Int := (a5 + (a23)) % 2
  let a46 : Int := (a15 + (a17)) % 2
  let a47 : Int := (a11 + (a27)) % 2
  let a48 : Int := (a10 + (a27)) % 2
  let a49 : Int := (a45 + (a46)) % 2
  let a50 : Int := (a31 + (a35)) % 2
  let a51 : Int := (a30 + (a47)) % 2
  let a52 : Int := (a42 + (a37)) % 2
  let a53 : Int := (a49 + (a3)) % 2
  let a54 : Int := (a26 + (a42)) % 2
  let a55 : Int := (a41 + (a50)) % 2
  let a56 : Int := (a55 + (a52)) % 2
  let a57 : Int := (a22 + (a53)) % 2
  let a58 : Int := (a22 + (a52)) % 2
  let a59 : Int := (a57 + (a55)) % 2
  let a60 : Int := (a57 + (a51)) % 2
  let a61 : Int := (a41 + (a60)) % 2
  let a62 : Int := (a26 + (a60)) % 2
  let b1 : Int := if j == 0 then 1 else 0
  let b2 : Int := if j == 1 then 1 else 0
  let b3 : Int := if j == 2 then 1 else 0
  let b4 : Int := if j == 3 then 1 else 0
  let b5 : Int := if j == 4 then 1 else 0
  let b6 : Int := if j == 5 then 1 else 0
  let b7 : Int := if j == 6 then 1 else 0
  let b8 : Int := if j == 7 then 1 else 0
  let b9 : Int := if j == 8 then 1 else 0
  let b10 : Int := if j == 9 then 1 else 0
  let b11 : Int := if j == 10 then 1 else 0
  let b12 : Int := if j == 11 then 1 else 0
  let b13 : Int := if j == 12 then 1 else 0
  let b14 : Int := if j == 13 then 1 else 0
  let b15 : Int := if j == 14 then 1 else 0
  let b16 : Int := if j == 15 then 1 else 0
  let b17 : Int := (b6 + (b7)) % 2
  let b18 : Int := (b17 + (b8)) % 2
  let b19 : Int := (b3 + (b18)) % 2
  let b20 : Int := (b11 + (b19)) % 2
  let b21 : Int := (b20 + (b9)) % 2
  let b22 : Int := (b12 + (b21)) % 2
  let b23 : Int := (b19 + (b22)) % 2
  let b24 : Int := (b10 + (b23)) % 2
  let b25 : Int := (b5 + (b18)) % 2
  let b26 : Int := (b14 + (b15)) % 2
  let b27 : Int := (b26 + (b16)) % 2
  let b28 : Int := (b13 + (b27)) % 2
  let b29 : Int := (b7 + (b25)) % 2
  let b30 : Int := (b18 + (b1)) % 2
  let b31 : Int := (b11 + (b24)) % 2
  let b32 : Int := (b23 + (b6)) % 2
  let b33 : Int := (b31 + (b15)) % 2
  let b34 : Int := (b24 + (b33)) % 2
  let b35 : Int := (b34 + (b32)) % 2
  let b36 : Int := (b35 + (b12)) % 2
  let b37 : Int := (b14 + (b2)) % 2
  let b38 : Int := (b3 + (b31)) % 2
  let b39 : Int := (b36 + (b16)) % 2
  let b40 : Int := (b3 + (b29)) % 2
  let b41 : Int := (b15 + (b29)) % 2
  let b42 : Int := (b33 + (b37)) % 2
  let b43 : Int := (b28 + (b37)) % 2
  let b44 : Int := (b2 + (b43)) % 2
  let b45 : Int := (b6 + (b44)) % 2
  let b46 : Int := (b29 + (b44)) % 2
  let b47 : Int := (b27 + (b1)) % 2
  let b48 : Int := (b46 + (b1)) % 2
  let b49 : Int := (b16 + (b48)) % 2
  let b50 : Int := (b8 + (b48)) % 2
  let b51 : Int := (b22 + (b4)) % 2
  let b52 : Int := (b2 + (b23)) % 2
  let b53 : Int := (b27 + (b9)) % 2
  let b54 : Int := (b9 + (b18)) % 2
  let b55 : Int := (b4 + (b48)) % 2
  let b56 : Int := (b22 + (b8)) % 2
  let b57 : Int := (b16 + (b42)) % 2
  let b58 : Int := (b12 + (b57)) % 2
  let b59 : Int := (b4 + (b57)) % 2
  let b60 : Int := (b59 + (b47)) % 2
  let b61 : Int := (b60 + (b38)) % 2
  let b62 : Int := (b36 + (b8)) % 2
  let z1 : Int := (a3) * (b24)
  let z2 : Int := (a44) * (b54)
  let z3 : Int := (a45) * (b38)
  let z4 : Int := (a23) * (b21)
  let z5 : Int := (a1) * (b61)
  let z6 : Int := (a27) * (b51)
  let z7 : Int := (a47) * (b52)
  let z8 : Int := (a61) * (b18)
  let z9 : Int := (a36) * (b40)
  let z10 : Int := (a29) * (b32)
  let z11 : Int := (a28) * (b56)
  let z12 : Int := (a62) * (b3)
  let z13 : Int := (a51) * (b23)
  let z14 : Int := (a13) * (b55)
  let z15 : Int := (a18) * (b43)
  let z16 : Int := (a17) * (b42)
  let z17 : Int := (a48) * (b30)
  let z18 : Int := (a37) * (b44)
  let z19 : Int := (a35) * (b45)
  let z20 : Int := (a25) * (b39)
  let z21 : Int := (a6) * (b62)
  let z22 : Int := (a40) * (b41)
  let z23 : Int := (a46) * (b33)
  let z24 : Int := (a53) * (b31)
  let z25 : Int := (a55) * (b36)
  let z26 : Int := (a11) * (b58)
  let z27 : Int := (a19) * (b49)
  let z28 : Int := (a32) * (b47)
  let z29 : Int := (a50) * (b6)
  let z30 : Int := (a56) * (b15)
  let z31 : Int := (a4) * (b28)
  let z32 : Int := (a34) * (b53)
  let z33 : Int := (a26) * (b4)
  let z34 : Int := (a43) * (b29)
  let z35 : Int := (a52) * (b16)
  let z36 : Int := (a59) * (b9)
  let z37 : Int := (a57) * (b12)
  let z38 : Int := (a41) * (b8)
  let z39 : Int := (a2) * (b25)
  let z40 : Int := (a58) * (b27)
  let z41 : Int := (a15) * (b35)
  let z42 : Int := (a5) * (b59)
  let z43 : Int := (a54) * (b1)
  let z44 : Int := (a42) * (b48)
  let z45 : Int := (a10) * (b50)
  let z46 : Int := (a22) * (b57)
  let z47 : Int := (a33) * (b2)
  let z48 : Int := (z25 + (z36)) % 2
  let z49 : Int := (z36 + (z20)) % 2
  let z50 : Int := (z32 + (z20)) % 2
  let z51 : Int := (z21 + (z49)) % 2
  let z52 : Int := (z2 + (z49)) % 2
  let z53 : Int := (z22 + (z51)) % 2
  let z54 : Int := (z39 + (z31)) % 2
  let z55 : Int := (z53 + (z31)) % 2
  let z56 : Int := (z19 + (z31)) % 2
  let z57 : Int := (z40 + (z50)) % 2
  let z58 : Int := (z34 + (z55)) % 2
  let z59 : Int := (z28 + (z57)) % 2
  let z60 : Int := (z48 + (z35)) % 2
  let z61 : Int := (z33 + (z35)) % 2
  let z62 : Int := (z55 + (z59)) % 2
  let z63 : Int := (z43 + (z59)) % 2
  let z64 : Int := (z62 + (z27)) % 2
  let z65 : Int := (z44 + (z27)) % 2
  let z66 : Int := (z46 + (z26)) % 2
  let z67 : Int := (z50 + (z26)) % 2
  let z68 : Int := (z18 + (z56)) % 2
  let z69 : Int := (z15 + (z68)) % 2
  let z70 : Int := (z66 + (z16)) % 2
  let z71 : Int := (z16 + (z69)) % 2
  let z72 : Int := (z47 + (z69)) % 2
  let z73 : Int := (z4 + (z52)) % 2
  let z74 : Int := (z8 + (z52)) % 2
  let z75 : Int := (z67 + (z72)) % 2
  let z76 : Int := (z7 + (z72)) % 2
  let z77 : Int := (z57 + (z70)) % 2
  let z78 : Int := (z42 + (z70)) % 2
  let z79 : Int := (z65 + (z45)) % 2
  let z80 : Int := (z56 + (z45)) % 2
  let z81 : Int := (z80 + (z63)) % 2
  let z82 : Int := (z17 + (z63)) % 2
  let z83 : Int := (z23 + (z41)) % 2
  let z84 : Int := (z51 + (z41)) % 2
  let z85 : Int := (z60 + (z84)) % 2
  let z86 : Int := (z30 + (z84)) % 2
  let z87 : Int := (z29 + (z86)) % 2
  let z88 : Int := (z83 + (z86)) % 2
  let z89 : Int := (z10 + (z86)) % 2
  let z90 : Int := (z68 + (z87)) % 2
  let z91 : Int := (z9 + (z58)) % 2
  let z92 : Int := (z90 + (z58)) % 2
  let z93 : Int := (z13 + (z89)) % 2
  let z94 : Int := (z11 + (z89)) % 2
  let z95 : Int := (z5 + (z82)) % 2
  let z96 : Int := (z95 + (z76)) % 2
  let z97 : Int := (z82 + (z54)) % 2
  let z98 : Int := (z91 + (z54)) % 2
  let z99 : Int := (z38 + (z85)) % 2
  let z100 : Int := (z37 + (z85)) % 2
  let z101 : Int := (z97 + (z74)) % 2
  let z102 : Int := (z71 + (z88)) % 2
  let z103 : Int := (z24 + (z88)) % 2
  let z104 : Int := (z3 + (z103)) % 2
  let z105 : Int := (z77 + (z103)) % 2
  let z106 : Int := (z61 + (z79)) % 2
  let z107 : Int := (z99 + (z79)) % 2
  let z108 : Int := (z92 + (z107)) % 2
  let z109 : Int := (z107 + (z14)) % 2
  let z110 : Int := (z106 + (z14)) % 2
  let z111 : Int := (z76 + (z1)) % 2
  let z112 : Int := (z104 + (z1)) % 2
  let z113 : Int := (z12 + (z112)) % 2
  let z114 : Int := (z73 + (z112)) % 2
  let z115 : Int := (z102 + (z87)) % 2
  let z116 : Int := (z93 + (z87)) % 2
  let z117 : Int := (z74 + (z116)) % 2
  let z118 : Int := (z111 + (z116)) % 2
  let z119 : Int := (z110 + (z78)) % 2
  let z120 : Int := (z94 + (z98)) % 2
  let z121 : Int := (z113 + (z98)) % 2
  let z122 : Int := (z78 + (z100)) % 2
  let z123 : Int := (z105 + (z100)) % 2
  let z124 : Int := (z6 + (z119)) % 2
  let z125 : Int := (z117 + (z121)) % 2
  let z126 : Int := (z125 + (z96)) % 2
  let z127 : Int := (z124 + (z96)) % 2
  [z101, z118, z121, z126, z64, z123, z114, z122, z81, z75, z127, z119, z108, z115, z120, z109]
theorem f444_exact : ∀ i j : Nat, i < 16 → j < 16 →
    f444 i j = target 4 4 4 0 1 i j := by
  apply checked
  decide +kernel
#print axioms f444_exact

def f445 (i j : Nat) : List Int :=
  let a1 : Int := if i == 0 then 1 else 0
  let a2 : Int := if i == 1 then 1 else 0
  let a3 : Int := if i == 2 then 1 else 0
  let a4 : Int := if i == 3 then 1 else 0
  let a5 : Int := if i == 4 then 1 else 0
  let a6 : Int := if i == 5 then 1 else 0
  let a7 : Int := if i == 6 then 1 else 0
  let a8 : Int := if i == 7 then 1 else 0
  let a9 : Int := if i == 8 then 1 else 0
  let a10 : Int := if i == 9 then 1 else 0
  let a11 : Int := if i == 10 then 1 else 0
  let a12 : Int := if i == 11 then 1 else 0
  let a13 : Int := if i == 12 then 1 else 0
  let a14 : Int := if i == 13 then 1 else 0
  let a15 : Int := if i == 14 then 1 else 0
  let a16 : Int := if i == 15 then 1 else 0
  let a17 : Int := (a7 + (a3)) % 2
  let a18 : Int := (a15 + (a7)) % 2
  let a19 : Int := (a9 + (a5)) % 2
  let a20 : Int := (a8 + (a4)) % 2
  let a21 : Int := (a1 + (a17)) % 2
  let a22 : Int := (a18 + (a16)) % 2
  let a23 : Int := (a1 + (a16)) % 2
  let a24 : Int := (a11 + (a23)) % 2
  let a25 : Int := (a13 + (a1)) % 2
  let a26 : Int := (a9 + (a10)) % 2
  let a27 : Int := (a1 + (a20)) % 2
  let a28 : Int := (a26 + (a27)) % 2
  let a29 : Int := (a20 + (a2)) % 2
  let a30 : Int := (a4 + (a2)) % 2
  let a31 : Int := (a2 + (a17)) % 2
  let a32 : Int := (a14 + (a25)) % 2
  let a33 : Int := (a17 + (a32)) % 2
  let a34 : Int := (a12 + (a26)) % 2
  let a35 : Int := (a11 + (a34)) % 2
  let a36 : Int := (a28 + (a35)) % 2
  let a37 : Int := (a24 + (a36)) % 2
  let a38 : Int := (a11 + (a19)) % 2
  let a39 : Int := (a13 + (a5)) % 2
  let a40 : Int := (a25 + (a19)) % 2
  let a41 : Int := (a16 + (a39)) % 2
  let a42 : Int := (a39 + (a14)) % 2
  let a43 : Int := (a30 + (a22)) % 2
  let a44 : Int := (a30 + (a1)) % 2
  let a45 : Int := (a3 + (a44)) % 2
  let a46 : Int := (a36 + (a45)) % 2
  let a47 : Int := (a43 + (a45)) % 2
  let a48 : Int := (a33 + (a47)) % 2
  let a49 : Int := (a12 + (a8)) % 2
  let a50 : Int := (a11 + (a49)) % 2
  let a51 : Int := (a26 + (a5)) % 2
  let a52 : Int := (a10 + (a49)) % 2
  let a53 : Int := (a14 + (a18)) % 2
  let a54 : Int := (a6 + (a52)) % 2
  let a55 : Int := (a43 + (a37)) % 2
  let a56 : Int := (a54 + (a53)) % 2
  let a57 : Int := (a56 + (a55)) % 2
  let a58 : Int := (a33 + (a40)) % 2
  let a59 : Int := (a28 + (a40)) % 2
  let a60 : Int := (a24 + (a40)) % 2
  let a61 : Int := (a47 + (a24)) % 2
  let a62 : Int := (a35 + (a60)) % 2
  let a63 : Int := (a58 + (a57)) % 2
  let a64 : Int := (a59 + (a57)) % 2
  let a65 : Int := (a61 + (a58)) % 2
  let b1 : Int := if j == 0 then 1 else 0
  let b2 : Int := if j == 1 then 1 else 0
  let b3 : Int := if j == 2 then 1 else 0
  let b4 : Int := if j == 3 then 1 else 0
  let b5 : Int := if j == 4 then 1 else 0
  let b6 : Int := if j == 5 then 1 else 0
  let b7 : Int := if j == 6 then 1 else 0
  let b8 : Int := if j == 7 then 1 else 0
  let b9 : Int := if j == 8 then 1 else 0
  let b10 : Int := if j == 9 then 1 else 0
  let b11 : Int := if j == 10 then 1 else 0
  let b12 : Int := if j == 11 then 1 else 0
  let b13 : Int := if j == 12 then 1 else 0
  let b14 : Int := if j == 13 then 1 else 0
  let b15 : Int := if j == 14 then 1 else 0
  let b16 : Int := if j == 15 then 1 else 0
  let b17 : Int := if j == 16 then 1 else 0
  let b18 : Int := if j == 17 then 1 else 0
  let b19 : Int := if j == 18 then 1 else 0
  let b20 : Int := if j == 19 then 1 else 0
  let b21 : Int := (b12 + (b17)) % 2
  let b22 : Int := (b20 + (b16)) % 2
  let b23 : Int := (b18 + (b20)) % 2
  let b24 : Int := (b3 + (b5)) % 2
  let b25 : Int := (b2 + (b5)) % 2
  let b26 : Int := (b21 + (b15)) % 2
  let b27 : Int := (b16 + (b6)) % 2
  let b28 : Int := (b27 + (b26)) % 2
  let b29 : Int := (b19 + (b28)) % 2
  let b30 : Int := (b29 + (b14)) % 2
  let b31 : Int := (b15 + (b11)) % 2
  let b32 : Int := (b8 + (b24)) % 2
  let b33 : Int := (b9 + (b29)) % 2
  let b34 : Int := (b26 + (b17)) % 2
  let b35 : Int := (b23 + (b8)) % 2
  let b36 : Int := (b10 + (b35)) % 2
  let b37 : Int := (b20 + (b35)) % 2
  let b38 : Int := (b6 + (b22)) % 2
  let b39 : Int := (b22 + (b1)) % 2
  let b40 : Int := (b5 + (b32)) % 2
  let b41 : Int := (b40 + (b39)) % 2
  let b42 : Int := (b4 + (b41)) % 2
  let b43 : Int := (b19 + (b42)) % 2
  let b44 : Int := (b37 + (b43)) % 2
  let b45 : Int := (b17 + (b44)) % 2
  let b46 : Int := (b25 + (b45)) % 2
  let b47 : Int := (b25 + (b7)) % 2
  let b48 : Int := (b34 + (b7)) % 2
  let b49 : Int := (b36 + (b48)) % 2
  let b50 : Int := (b15 + (b48)) % 2
  let b51 : Int := (b11 + (b30)) % 2
  let b52 : Int := (b6 + (b51)) % 2
  let b53 : Int := (b13 + (b51)) % 2
  let b54 : Int := (b34 + (b53)) % 2
  let b55 : Int := (b6 + (b53)) % 2
  let b56 : Int := (b23 + (b55)) % 2
  let b57 : Int := (b46 + (b56)) % 2
  let b58 : Int := (b24 + (b57)) % 2
  let b59 : Int := (b13 + (b58)) % 2
  let b60 : Int := (b50 + (b59)) % 2
  let b61 : Int := (b14 + (b60)) % 2
  let b62 : Int := (b54 + (b29)) % 2
  let b63 : Int := (b1 + (b31)) % 2
  let b64 : Int := (b21 + (b63)) % 2
  let b65 : Int := (b14 + (b64)) % 2
  let b66 : Int := (b4 + (b65)) % 2
  let b67 : Int := (b65 + (b19)) % 2
  let b68 : Int := (b6 + (b31)) % 2
  let b69 : Int := (b42 + (b9)) % 2
  let b70 : Int := (b46 + (b49)) % 2
  let b71 : Int := (b70 + (b33)) % 2
  let b72 : Int := (b61 + (b9)) % 2
  let b73 : Int := (b61 + (b4)) % 2
  let z1 : Int := (a46) * (b34)
  let z2 : Int := (a20) * (b43)
  let z3 : Int := (a38) * (b63)
  let z4 : Int := (a14) * (b72)
  let z5 : Int := (a35) * (b62)
  let z6 : Int := (a2) * (b33)
  let z7 : Int := (a37) * (b19)
  let z8 : Int := (a28) * (b45)
  let z9 : Int := (a36) * (b17)
  let z10 : Int := (a52) * (b38)
  let z11 : Int := (a53) * (b68)
  let z12 : Int := (a34) * (b56)
  let z13 : Int := (a17) * (b60)
  let z14 : Int := (a65) * (b31)
  let z15 : Int := (a32) * (b57)
  let z16 : Int := (a10) * (b69)
  let z17 : Int := (a44) * (b56)
  let z18 : Int := (a47) * (b13)
  let z19 : Int := (a14) * (b71)
  let z20 : Int := (a59) * (b42)
  let z21 : Int := (a43) * (b55)
  let z22 : Int := (a2) * (b49)
  let z23 : Int := (a55) * (b29)
  let z24 : Int := (a21) * (b59)
  let z25 : Int := (a31) * (b48)
  let z26 : Int := (a1) * (b66)
  let z27 : Int := (a49) * (b28)
  let z28 : Int := (a6) * (b10)
  let z29 : Int := (a42) * (b32)
  let z30 : Int := (a18) * (b30)
  let z31 : Int := (a60) * (b1)
  let z32 : Int := (a61) * (b14)
  let z33 : Int := (a8) * (b20)
  let z34 : Int := (a33) * (b58)
  let z35 : Int := (a41) * (b39)
  let z36 : Int := (a56) * (b6)
  let z37 : Int := (a5) * (b5)
  let z38 : Int := (a22) * (b52)
  let z39 : Int := (a40) * (b4)
  let z40 : Int := (a19) * (b73)
  let z41 : Int := (a26) * (b46)
  let z42 : Int := (a1) * (b46)
  let z43 : Int := (a57) * (b9)
  let z44 : Int := (a24) * (b65)
  let z45 : Int := (a62) * (b22)
  let z46 : Int := (a63) * (b7)
  let z47 : Int := (a23) * (b56)
  let z48 : Int := (a11) * (b64)
  let z49 : Int := (a16) * (b67)
  let z50 : Int := (a29) * (b35)
  let z51 : Int := (a48) * (b62)
  let z52 : Int := (a27) * (b44)
  let z53 : Int := (a10) * (b71)
  let z54 : Int := (a45) * (b62)
  let z55 : Int := (a64) * (b8)
  let z56 : Int := (a7) * (b15)
  let z57 : Int := (a39) * (b41)
  let z58 : Int := (a50) * (b26)
  let z59 : Int := (a58) * (b61)
  let z60 : Int := (a51) * (b47)
  let z61 : Int := (z5 + (z12)) % 2
  let z62 : Int := (z56 + (z33)) % 2
  let z63 : Int := (z58 + (z33)) % 2
  let z64 : Int := (z38 + (z33)) % 2
  let z65 : Int := (z37 + (z62)) % 2
  let z66 : Int := (z59 + (z4)) % 2
  let z67 : Int := (z20 + (z16)) % 2
  let z68 : Int := (z67 + (z2)) % 2
  let z69 : Int := (z46 + (z25)) % 2
  let z70 : Int := (z66 + (z13)) % 2
  let z71 : Int := (z25 + (z13)) % 2
  let z72 : Int := (z22 + (z42)) % 2
  let z73 : Int := (z15 + (z42)) % 2
  let z74 : Int := (z23 + (z30)) % 2
  let z75 : Int := (z74 + (z32)) % 2
  let z76 : Int := (z68 + (z39)) % 2
  let z77 : Int := (z32 + (z39)) % 2
  let z78 : Int := (z76 + (z57)) % 2
  let z79 : Int := (z63 + (z1)) % 2
  let z80 : Int := (z9 + (z79)) % 2
  let z81 : Int := (z44 + (z48)) % 2
  let z82 : Int := (z79 + (z48)) % 2
  let z83 : Int := (z52 + (z80)) % 2
  let z84 : Int := (z81 + (z26)) % 2
  let z85 : Int := (z80 + (z26)) % 2
  let z86 : Int := (z18 + (z85)) % 2
  let z87 : Int := (z24 + (z85)) % 2
  let z88 : Int := (z64 + (z86)) % 2
  let z89 : Int := (z84 + (z49)) % 2
  let z90 : Int := (z86 + (z49)) % 2
  let z91 : Int := (z3 + (z62)) % 2
  let z92 : Int := (z87 + (z62)) % 2
  let z93 : Int := (z31 + (z90)) % 2
  let z94 : Int := (z35 + (z90)) % 2
  let z95 : Int := (z93 + (z82)) % 2
  let z96 : Int := (z91 + (z82)) % 2
  let z97 : Int := (z14 + (z96)) % 2
  let z98 : Int := (z70 + (z40)) % 2
  let z99 : Int := (z96 + (z40)) % 2
  let z100 : Int := (z45 + (z94)) % 2
  let z101 : Int := (z57 + (z94)) % 2
  let z102 : Int := (z2 + (z83)) % 2
  let z103 : Int := (z8 + (z83)) % 2
  let z104 : Int := (z30 + (z88)) % 2
  let z105 : Int := (z21 + (z88)) % 2
  let z106 : Int := (z104 + (z4)) % 2
  let z107 : Int := (z71 + (z92)) % 2
  let z108 : Int := (z34 + (z92)) % 2
  let z109 : Int := (z4 + (z97)) % 2
  let z110 : Int := (z36 + (z97)) % 2
  let z111 : Int := (z106 + (z11)) % 2
  let z112 : Int := (z110 + (z11)) % 2
  let z113 : Int := (z51 + (z108)) % 2
  let z114 : Int := (z73 + (z108)) % 2
  let z115 : Int := (z55 + (z101)) % 2
  let z116 : Int := (z29 + (z101)) % 2
  let z117 : Int := (z116 + (z65)) % 2
  let z118 : Int := (z19 + (z117)) % 2
  let z119 : Int := (z114 + (z117)) % 2
  let z120 : Int := (z60 + (z99)) % 2
  let z121 : Int := (z69 + (z99)) % 2
  let z122 : Int := (z54 + (z105)) % 2
  let z123 : Int := (z17 + (z105)) % 2
  let z124 : Int := (z72 + (z50)) % 2
  let z125 : Int := (z123 + (z50)) % 2
  let z126 : Int := (z41 + (z103)) % 2
  let z127 : Int := (z61 + (z103)) % 2
  let z128 : Int := (z124 + (z102)) % 2
  let z129 : Int := (z102 + (z125)) % 2
  let z130 : Int := (z115 + (z125)) % 2
  let z131 : Int := (z28 + (z65)) % 2
  let z132 : Int := (z120 + (z65)) % 2
  let z133 : Int := (z77 + (z89)) % 2
  let z134 : Int := (z7 + (z89)) % 2
  let z135 : Int := (z75 + (z134)) % 2
  let z136 : Int := (z1 + (z27)) % 2
  let z137 : Int := (z135 + (z27)) % 2
  let z138 : Int := (z133 + (z98)) % 2
  let z139 : Int := (z43 + (z98)) % 2
  let z140 : Int := (z134 + (z78)) % 2
  let z141 : Int := (z139 + (z78)) % 2
  let z142 : Int := (z109 + (z95)) % 2
  let z143 : Int := (z100 + (z95)) % 2
  let z144 : Int := (z10 + (z143)) % 2
  let z145 : Int := (z16 + (z143)) % 2
  let z146 : Int := (z127 + (z145)) % 2
  let z147 : Int := (z53 + (z145)) % 2
  let z148 : Int := (z112 + (z144)) % 2
  let z149 : Int := (z136 + (z144)) % 2
  let z150 : Int := (z113 + (z142)) % 2
  let z151 : Int := (z126 + (z132)) % 2
  let z152 : Int := (z147 + (z132)) % 2
  let z153 : Int := (z6 + (z137)) % 2
  let z154 : Int := (z122 + (z137)) % 2
  let z155 : Int := (z47 + (z119)) % 2
  let z156 : Int := (z130 + (z119)) % 2
  let z157 : Int := (z141 + (z153)) % 2
  let z158 : Int := (z152 + (z149)) % 2
  let z159 : Int := (z118 + (z111)) % 2
  let z160 : Int := (z142 + (z111)) % 2
  let z161 : Int := (z121 + (z151)) % 2
  let z162 : Int := (z150 + (z138)) % 2
  let z163 : Int := (z146 + (z140)) % 2
  let z164 : Int := (z128 + (z107)) % 2
  [z154, z107, z129, z153, z164, z148, z161, z156, z157, z131, z149, z151, z163, z140, z158, z160, z162, z155, z138, z159]
theorem f445_exact : ∀ i j : Nat, i < 16 → j < 20 →
    f445 i j = target 4 4 5 0 1 i j := by
  apply checked
  decide +kernel
#print axioms f445_exact

def fsym (i j : Nat) : List Int :=
  let a1 : Int := if i == 0 then 1 else 0
  let a2 : Int := if i == 1 then 1 else 0
  let a3 : Int := if i == 2 then 1 else 0
  let a4 : Int := if i == 3 then 1 else 0
  let a5 : Int := if i == 4 then 1 else 0
  let a6 : Int := if i == 5 then 1 else 0
  let a7 : Int := if i == 6 then 1 else 0
  let a8 : Int := if i == 7 then 1 else 0
  let a9 : Int := if i == 8 then 1 else 0
  let a10 : Int := if i == 9 then 1 else 0
  let a11 : Int := (a2 + (a7)) % 2
  let a12 : Int := (a6 + (a11)) % 2
  let a13 : Int := (a5 + (a12)) % 2
  let a14 : Int := (a1 + (a2)) % 2
  let a15 : Int := (a14 + (a3)) % 2
  let a16 : Int := (a10 + (a4)) % 2
  let a17 : Int := (a7 + (a16)) % 2
  let a18 : Int := (a3 + (a9)) % 2
  let a19 : Int := (a7 + (a13)) % 2
  let a20 : Int := (a6 + (a9)) % 2
  let a21 : Int := (a12 + (a2)) % 2
  let a22 : Int := (a2 + (a13)) % 2
  let a23 : Int := (a6 + (a13)) % 2
  let a24 : Int := (a4 + (a9)) % 2
  let a25 : Int := (a3 + (a20)) % 2
  let a26 : Int := (a8 + (a25)) % 2
  let a27 : Int := (a9 + (a26)) % 2
  let a28 : Int := (a3 + (a26)) % 2
  let a29 : Int := (a24 + (a7)) % 2
  let a30 : Int := (a15 + (a29)) % 2
  let a31 : Int := (a7 + (a4)) % 2
  let a32 : Int := (a24 + (a17)) % 2
  let a33 : Int := (a9 + (a16)) % 2
  let a34 : Int := (a8 + (a18)) % 2
  let a35 : Int := (a23 + (a4)) % 2
  let a36 : Int := (a35 + (a34)) % 2
  let a37 : Int := (a30 + (a27)) % 2
  let a38 : Int := (a30 + (a19)) % 2
  let b1 : Int := if j == 0 then 1 else 0
  let b2 : Int := if j == 1 then 1 else 0
  let b3 : Int := if j == 2 then 1 else 0
  let b4 : Int := if j == 3 then 1 else 0
  let b5 : Int := if j == 4 then 1 else 0
  let b6 : Int := if j == 5 then 1 else 0
  let b7 : Int := if j == 6 then 1 else 0
  let b8 : Int := if j == 7 then 1 else 0
  let b9 : Int := if j == 8 then 1 else 0
  let b10 : Int := if j == 9 then 1 else 0
  let b11 : Int := (b10 + (b4)) % 2
  let b12 : Int := (b1 + (b4)) % 2
  let b13 : Int := (b9 + (b8)) % 2
  let b14 : Int := (b7 + (b5)) % 2
  let b15 : Int := (b8 + (b3)) % 2
  let b16 : Int := (b6 + (b5)) % 2
  let b17 : Int := (b2 + (b5)) % 2
  let b18 : Int := (b17 + (b15)) % 2
  let b19 : Int := (b14 + (b13)) % 2
  let b20 : Int := (b18 + (b19)) % 2
  let b21 : Int := (b13 + (b12)) % 2
  let b22 : Int := (b3 + (b14)) % 2
  let b23 : Int := (b8 + (b6)) % 2
  let b24 : Int := (b18 + (b23)) % 2
  let b25 : Int := (b6 + (b11)) % 2
  let b26 : Int := (b7 + (b11)) % 2
  let b27 : Int := (b9 + (b11)) % 2
  let b28 : Int := (b12 + (b14)) % 2
  let b29 : Int := (b18 + (b16)) % 2
  let b30 : Int := (b4 + (b16)) % 2
  let b31 : Int := (b24 + (b22)) % 2
  let b32 : Int := (b24 + (b30)) % 2
  let b33 : Int := (b22 + (b30)) % 2
  let b34 : Int := (b20 + (b33)) % 2
  let b35 : Int := (b20 + (b25)) % 2
  let b36 : Int := (b12 + (b25)) % 2
  let b37 : Int := (b22 + (b27)) % 2
  let b38 : Int := (b18 + (b37)) % 2
  let b39 : Int := (b20 + (b32)) % 2
  let b40 : Int := (b33 + (b39)) % 2
  let z1 : Int := (a33) * (b27)
  let z2 : Int := (a3) * (b21)
  let z3 : Int := (a29) * (b35)
  let z4 : Int := (a4) * (b36)
  let z5 : Int := (a36) * (b6)
  let z6 : Int := (a16) * (b39)
  let z7 : Int := (a38) * (b2)
  let z8 : Int := (a26) * (b40)
  let z9 : Int := (a23) * (b16)
  let z10 : Int := (a11) * (b33)
  let z11 : Int := (a25) * (b29)
  let z12 : Int := (a27) * (b13)
  let z13 : Int := (a12) * (b24)
  let z14 : Int := (a13) * (b31)
  let z15 : Int := (a7) * (b37)
  let z16 : Int := (a15) * (b12)
  let z17 : Int := (a28) * (b15)
  let z18 : Int := (a34) * (b23)
  let z19 : Int := (a2) * (b28)
  let z20 : Int := (a18) * (b34)
  let z21 : Int := (a24) * (b31)
  let z22 : Int := (a19) * (b14)
  let z23 : Int := (a21) * (b20)
  let z24 : Int := (a6) * (b19)
  let z25 : Int := (a17) * (b26)
  let z26 : Int := (a31) * (b40)
  let z27 : Int := (a30) * (b32)
  let z28 : Int := (a22) * (b17)
  let z29 : Int := (a20) * (b20)
  let z30 : Int := (a37) * (b3)
  let z31 : Int := (a9) * (b38)
  let z32 : Int := (a32) * (b11)
  let z33 : Int := (z22 + (z14)) % 2
  let z34 : Int := (z33 + (z28)) % 2
  let z35 : Int := (z13 + (z34)) % 2
  let z36 : Int := (z8 + (z12)) % 2
  let z37 : Int := (z28 + (z9)) % 2
  let z38 : Int := (z2 + (z17)) % 2
  let z39 : Int := (z36 + (z17)) % 2
  let z40 : Int := (z31 + (z29)) % 2
  let z41 : Int := (z15 + (z23)) % 2
  let z42 : Int := (z3 + (z21)) % 2
  let z43 : Int := (z20 + (z11)) % 2
  let z44 : Int := (z26 + (z42)) % 2
  let z45 : Int := (z1 + (z32)) % 2
  let z46 : Int := (z42 + (z40)) % 2
  let z47 : Int := (z36 + (z44)) % 2
  let z48 : Int := (z32 + (z44)) % 2
  let z49 : Int := (z9 + (z34)) % 2
  let z50 : Int := (z41 + (z34)) % 2
  let z51 : Int := (z6 + (z45)) % 2
  let z52 : Int := (z46 + (z45)) % 2
  let z53 : Int := (z47 + (z5)) % 2
  let z54 : Int := (z10 + (z37)) % 2
  let z55 : Int := (z5 + (z37)) % 2
  let z56 : Int := (z11 + (z29)) % 2
  let z57 : Int := (z41 + (z29)) % 2
  let z58 : Int := (z51 + (z25)) % 2
  let z59 : Int := (z57 + (z25)) % 2
  let z60 : Int := (z4 + (z48)) % 2
  let z61 : Int := (z59 + (z48)) % 2
  let z62 : Int := (z55 + (z21)) % 2
  let z63 : Int := (z61 + (z21)) % 2
  let z64 : Int := (z54 + (z35)) % 2
  let z65 : Int := (z19 + (z64)) % 2
  let z66 : Int := (z50 + (z64)) % 2
  let z67 : Int := (z56 + (z24)) % 2
  let z68 : Int := (z35 + (z24)) % 2
  let z69 : Int := (z52 + (z23)) % 2
  let z70 : Int := (z68 + (z23)) % 2
  let z71 : Int := (z14 + (z66)) % 2
  let z72 : Int := (z67 + (z39)) % 2
  let z73 : Int := (z18 + (z39)) % 2
  let z74 : Int := (z46 + (z43)) % 2
  let z75 : Int := (z73 + (z43)) % 2
  let z76 : Int := (z38 + (z75)) % 2
  let z77 : Int := (z40 + (z75)) % 2
  let z78 : Int := (z60 + (z58)) % 2
  let z79 : Int := (z74 + (z70)) % 2
  let z80 : Int := (z12 + (z77)) % 2
  let z81 : Int := (z53 + (z77)) % 2
  let z82 : Int := (z16 + (z81)) % 2
  let z83 : Int := (z30 + (z81)) % 2
  let z84 : Int := (z27 + (z83)) % 2
  let z85 : Int := (z79 + (z83)) % 2
  let z86 : Int := (z62 + (z7)) % 2
  let z87 : Int := (z84 + (z7)) % 2
  let z88 : Int := (z82 + (z65)) % 2
  let z89 : Int := (z88 + (z87)) % 2
  let z90 : Int := (z66 + (z87)) % 2
  let z91 : Int := (z86 + (z72)) % 2
  let z92 : Int := (z89 + (z76)) % 2
  [z92, z91, z85, z90, z65, z49, z70, z71, z76, z72, z73, z80, z78, z63, z69, z58]
theorem fsym_exact : ∀ i j : Nat, i < 10 → j < 10 →
    fsym i j = target 4 4 4 1 1 i j := by
  apply checked
  decide +kernel
#print axioms fsym_exact

def oblique (i j : Nat) : List Int :=
  let a1 : Int := if i == 0 then 1 else 0
  let a2 : Int := if i == 1 then 1 else 0
  let a3 : Int := if i == 2 then 1 else 0
  let a4 : Int := if i == 3 then 1 else 0
  let a5 : Int := if i == 4 then 1 else 0
  let a6 : Int := if i == 5 then 1 else 0
  let a7 : Int := (a4 + (a5))
  let a8 : Int := (-a7 + (-a7))
  let a9 : Int := (a3 + (a3))
  let a10 : Int := (-a5 + (a4))
  let a11 : Int := (a10 + (a10))
  let a12 : Int := (a5 + (-a2))
  let a13 : Int := (a12 + (-a2))
  let a14 : Int := (-a6 + (a9))
  let a15 : Int := (a13 + (-a14))
  let a16 : Int := (-a10 + (a1))
  let a17 : Int := (a1 + (a1))
  let a18 : Int := (a4 + (a6))
  let a19 : Int := (-a4 + (a6))
  let a20 : Int := (-a9 + (-a17))
  let a21 : Int := (-a4 + (a17))
  let a22 : Int := (a14 + (-a21))
  let a23 : Int := (-a2 + (-a3))
  let a24 : Int := (a16 + (-a3))
  let a25 : Int := (a23 + (-a8))
  let a26 : Int := (-a13 + (a8))
  let a27 : Int := (-a19 + (a22))
  let a28 : Int := (-a13 + (-a24))
  let a29 : Int := (-a21 + (a15))
  let a30 : Int := (-a14 + (a29))
  let a31 : Int := (-a22 + (-a29))
  let a32 : Int := (a26 + (a31))
  let b1 : Int := if j == 0 then 1 else 0
  let b2 : Int := if j == 1 then 1 else 0
  let b3 : Int := if j == 2 then 1 else 0
  let b4 : Int := if j == 3 then 1 else 0
  let b5 : Int := if j == 4 then 1 else 0
  let b6 : Int := if j == 5 then 1 else 0
  let b7 : Int := if j == 6 then 1 else 0
  let b8 : Int := if j == 7 then 1 else 0
  let b9 : Int := if j == 8 then 1 else 0
  let b10 : Int := (-b1 + (-b7))
  let b11 : Int := (-b7 + (-b9))
  let b12 : Int := (-b9 + (b11))
  let b13 : Int := (b3 + (b11))
  let b14 : Int := (-b5 + (-b5))
  let b15 : Int := (b6 + (b4))
  let b16 : Int := (b6 + (-b13))
  let b17 : Int := (-b13 + (-b15))
  let b18 : Int := (-b13 + (b15))
  let b19 : Int := (-b8 + (b18))
  let b20 : Int := (-b18 + (-b18))
  let b21 : Int := (b14 + (-b20))
  let b22 : Int := (b19 + (-b2))
  let b23 : Int := (b19 + (b2))
  let b24 : Int := (b10 + (b4))
  let b25 : Int := (b10 + (-b4))
  let b26 : Int := (-b25 + (-b25))
  let b27 : Int := (b7 + (b7))
  let b28 : Int := (b27 + (b27))
  let b29 : Int := (-b27 + (-b25))
  let b30 : Int := (-b20 + (b25))
  let b31 : Int := (-b21 + (b23))
  let b32 : Int := (b29 + (-b23))
  let b33 : Int := (b31 + (b23))
  let b34 : Int := (-b17 + (-b24))
  let b35 : Int := (-b21 + (b34))
  let b36 : Int := (b17 + (-b34))
  let b37 : Int := (b23 + (-b16))
  let b38 : Int := (b22 + (b30))
  let b39 : Int := (-b22 + (b30))
  let b40 : Int := (-b39 + (-b12))
  let b41 : Int := (b40 + (-b12))
  let b42 : Int := (b35 + (-b24))
  let b43 : Int := (-b36 + (b26))
  let z1 : Int := (a20) * (-b41)
  let z2 : Int := (-a11) * (-b24)
  let z3 : Int := (a31) * (-b17)
  let z4 : Int := (a25) * (b26)
  let z5 : Int := (-a7) * (b36)
  let z6 : Int := (-a5) * (-b21)
  let z7 : Int := (a7) * (b43)
  let z8 : Int := (-a11) * (b16)
  let z9 : Int := (a30) * (-b22)
  let z10 : Int := (-a11) * (b37)
  let z11 : Int := (a13) * (b42)
  let z12 : Int := (a28) * (b21)
  let z13 : Int := (-a15) * (b38)
  let z14 : Int := (-a19) * (-b32)
  let z15 : Int := (a24) * (b33)
  let z16 : Int := (-a18) * (-b39)
  let z17 : Int := (a27) * (-b32)
  let z18 : Int := (-a19) * (b28)
  let z19 : Int := (-a18) * (b41)
  let z20 : Int := (a32) * (-b36)
  let z21 : Int := (z4 + (z10))
  let z22 : Int := (-z3 + (z11))
  let z23 : Int := (z21 + (z12))
  let z24 : Int := (-z9 + (z13))
  let z25 : Int := (z23 + (-z15))
  let z26 : Int := (z22 + (z17))
  let z27 : Int := (z7 + (-z5))
  let z28 : Int := (z18 + (-z27))
  let z29 : Int := (-z8 + (-z14))
  let z30 : Int := (z1 + (z5))
  let z31 : Int := (-z14 + (z5))
  let z32 : Int := (-z28 + (-z2))
  let z33 : Int := (z25 + (-z29))
  let z34 : Int := (-z16 + (z29))
  let z35 : Int := (-z6 + (-z34))
  let z36 : Int := (z26 + (z31))
  let z37 : Int := (z34 + (-z31))
  let z38 : Int := (z30 + (-z37))
  let z39 : Int := (-z19 + (-z37))
  let z40 : Int := (-z35 + (-z35))
  let z41 : Int := (z28 + (z39))
  let z42 : Int := (z41 + (z39))
  let z43 : Int := (z33 + (-z27))
  let z44 : Int := (z43 + (-z27))
  let z45 : Int := (-z35 + (z36))
  let z46 : Int := (z44 + (-z36))
  let z47 : Int := (z38 + (z24))
  let z48 : Int := (z45 + (-z24))
  let z49 : Int := (-z40 + (-z40))
  let z50 : Int := (-z32 + (-z32))
  let z51 : Int := (z49 + (-z50))
  let z52 : Int := (z47 + (z46))
  let z53 : Int := (-z2 + (-z46))
  let z54 : Int := (z53 + (-z46))
  let z55 : Int := (z20 + (z54))
  let z56 : Int := (z54 + (-z48))
  let z57 : Int := (z56 + (-z48))
  [z55, z57, z52, -z50, z51, z42]
theorem oblique_exact : ∀ i j : Nat, i < 6 → j < 9 →
    oblique i j = target 2 3 3 0 8 i j := by
  apply checked
  decide +kernel
#print axioms oblique_exact

def skew20 (i j : Nat) : List Int :=
  let a1 : Int := if i == 0 then 1 else 0
  let a2 : Int := if i == 1 then 1 else 0
  let a3 : Int := if i == 2 then 1 else 0
  let a4 : Int := if i == 3 then 1 else 0
  let a5 : Int := if i == 4 then 1 else 0
  let a6 : Int := if i == 5 then 1 else 0
  let a7 : Int := (-a4 + (a6))
  let a8 : Int := (-a3 + (-a3))
  let a9 : Int := (a8 + (-a6))
  let a10 : Int := (a5 + (a6))
  let a11 : Int := (a7 + (a1))
  let a12 : Int := (a10 + (a10))
  let a13 : Int := (a10 + (-a11))
  let a14 : Int := (a9 + (a13))
  let a15 : Int := (a13 + (-a2))
  let a16 : Int := (-a5 + (-a2))
  let a17 : Int := (-a14 + (-a16))
  let a18 : Int := (a2 + (-a14))
  let a19 : Int := (a10 + (-a14))
  let a20 : Int := (a1 + (-a14))
  let a21 : Int := (a17 + (a1))
  let a22 : Int := (a14 + (a7))
  let a23 : Int := (a22 + (a15))
  let a24 : Int := (a17 + (-a7))
  let a25 : Int := (-a5 + (a23))
  let a26 : Int := (a2 + (-a25))
  let a27 : Int := (a1 + (a18))
  let b1 : Int := if j == 0 then 1 else 0
  let b2 : Int := if j == 1 then 1 else 0
  let b3 : Int := if j == 2 then 1 else 0
  let b4 : Int := if j == 3 then 1 else 0
  let b5 : Int := if j == 4 then 1 else 0
  let b6 : Int := if j == 5 then 1 else 0
  let b7 : Int := (b3 + (-b1))
  let b8 : Int := (b4 + (b4))
  let b9 : Int := (b8 + (b1))
  let b10 : Int := (b2 + (-b1))
  let b11 : Int := (b1 + (b5))
  let b12 : Int := (-b11 + (b6))
  let b13 : Int := (-b2 + (-b12))
  let b14 : Int := (-b9 + (b13))
  let b15 : Int := (-b6 + (-b9))
  let b16 : Int := (b6 + (b10))
  let b17 : Int := (-b7 + (b16))
  let b18 : Int := (-b14 + (b17))
  let b19 : Int := (-b14 + (b5))
  let b20 : Int := (-b2 + (-b5))
  let b21 : Int := (-b2 + (b11))
  let b22 : Int := (-b17 + (-b20))
  let b23 : Int := (-b2 + (b18))
  let b24 : Int := (-b7 + (-b15))
  let b25 : Int := (b11 + (b23))
  let z1 : Int := (-a14) * (-b16)
  let z2 : Int := (a19) * (b6)
  let z3 : Int := (a17) * (-b12)
  let z4 : Int := (-a25) * (-b20)
  let z5 : Int := (a11) * (-b15)
  let z6 : Int := (a1) * (b24)
  let z7 : Int := (-a7) * (b9)
  let z8 : Int := (a26) * (b2)
  let z9 : Int := (a12) * (b25)
  let z10 : Int := (a27) * (b21)
  let z11 : Int := (-a22) * (b17)
  let z12 : Int := (-a23) * (b5)
  let z13 : Int := (-a15) * (-b14)
  let z14 : Int := (a24) * (b22)
  let z15 : Int := (a2) * (b18)
  let z16 : Int := (a20) * (-b10)
  let z17 : Int := (-a13) * (b19)
  let z18 : Int := (a18) * (b13)
  let z19 : Int := (a21) * (b11)
  let z20 : Int := (-a16) * (b23)
  let z21 : Int := (z4 + (-z12))
  let z22 : Int := (z8 + (-z21))
  let z23 : Int := (z19 + (-z10))
  let z24 : Int := (-z3 + (z23))
  let z25 : Int := (-z23 + (z21))
  let z26 : Int := (z1 + (-z18))
  let z27 : Int := (z20 + (-z15))
  let z28 : Int := (z18 + (z24))
  let z29 : Int := (-z26 + (z16))
  let z30 : Int := (-z24 + (-z29))
  let z31 : Int := (z10 + (-z29))
  let z32 : Int := (-z2 + (-z30))
  let z33 : Int := (z31 + (z22))
  let z34 : Int := (-z15 + (z33))
  let z35 : Int := (-z12 + (z33))
  let z36 : Int := (-z7 + (-z5))
  let z37 : Int := (z32 + (-z22))
  let z38 : Int := (-z22 + (-z32))
  let z39 : Int := (-z26 + (z35))
  let z40 : Int := (z6 + (-z32))
  let z41 : Int := (-z32 + (-z25))
  let z42 : Int := (-z13 + (-z34))
  let z43 : Int := (z5 + (-z17))
  let z44 : Int := (z42 + (z17))
  let z45 : Int := (z35 + (z44))
  let z46 : Int := (z34 + (z45))
  let z47 : Int := (-z14 + (-z45))
  let z48 : Int := (-z11 + (z47))
  let z49 : Int := (-z47 + (-z30))
  let z50 : Int := (-z16 + (-z21))
  let z51 : Int := (z48 + (z21))
  let z52 : Int := (z50 + (-z41))
  let z53 : Int := (z43 + (z51))
  let z54 : Int := (z41 + (z53))
  let z55 : Int := (z9 + (-z54))
  let z56 : Int := (z55 + (-z54))
  let z57 : Int := (z48 + (-z27))
  let z58 : Int := (-z53 + (z27))
  let z59 : Int := (z52 + (-z58))
  let z60 : Int := (z7 + (-z58))
  let z61 : Int := (z30 + (-z36))
  let z62 : Int := (z40 + (z36))
  let z63 : Int := (z57 + (z28))
  let z64 : Int := (z49 + (z62))
  let z65 : Int := (-z64 + (-z38))
  let z66 : Int := (-z64 + (z38))
  let z67 : Int := (z31 + (z31))
  let z68 : Int := (-z60 + (z37))
  let z69 : Int := (-z60 + (-z37))
  let z70 : Int := (-z28 + (-z28))
  let z71 : Int := (z62 + (z62))
  let z72 : Int := (-z39 + (-z39))
  let z73 : Int := (z44 + (z44))
  let z74 : Int := (-z25 + (-z25))
  let z75 : Int := (z70 + (z51))
  let z76 : Int := (z75 + (z51))
  [z66, z46, z61, z67, z76, z69, z70, z71, z56, z72, z68, z73, z74, z59, z63, z65]
theorem skew20_exact : ∀ i j : Nat, i < 6 → j < 6 →
    skew20 i j = target 4 4 4 2 2 i j := by
  apply checked
  decide +kernel
#print axioms skew20_exact

def skew22 (i j : Nat) : List Int :=
  let a1 : Int := if i == 0 then 1 else 0
  let a2 : Int := if i == 1 then 1 else 0
  let a3 : Int := if i == 2 then 1 else 0
  let a4 : Int := if i == 3 then 1 else 0
  let a5 : Int := if i == 4 then 1 else 0
  let a6 : Int := if i == 5 then 1 else 0
  let a7 : Int := (-a2 + (-a4))
  let a8 : Int := (a5 + (-a3))
  let a9 : Int := (a1 + (-a4))
  let a10 : Int := (a6 + (a3))
  let a11 : Int := (a3 + (a9))
  let a12 : Int := (a6 + (a9))
  let a13 : Int := (a2 + (a8))
  let a14 : Int := (a4 + (a13))
  let a15 : Int := (-a1 + (a14))
  let a16 : Int := (a12 + (-a7))
  let a17 : Int := (a2 + (-a11))
  let a18 : Int := (a5 + (a16))
  let a19 : Int := (-a2 + (a18))
  let b1 : Int := if j == 0 then 1 else 0
  let b2 : Int := if j == 1 then 1 else 0
  let b3 : Int := if j == 2 then 1 else 0
  let b4 : Int := if j == 3 then 1 else 0
  let b5 : Int := if j == 4 then 1 else 0
  let b6 : Int := if j == 5 then 1 else 0
  let b7 : Int := (-b6 + (-b4))
  let b8 : Int := (-b1 + (b7))
  let b9 : Int := (b3 + (b8))
  let b10 : Int := (b2 + (-b9))
  let b11 : Int := (-b9 + (b7))
  let b12 : Int := (-b6 + (b5))
  let b13 : Int := (-b2 + (b3))
  let b14 : Int := (b4 + (-b13))
  let b15 : Int := (-b13 + (b5))
  let b16 : Int := (-b9 + (b5))
  let b17 : Int := (b5 + (b14))
  let b18 : Int := (b4 + (b5))
  let b19 : Int := (b2 + (b16))
  let b20 : Int := (b2 + (b12))
  let z1 : Int := (a18) * (b19)
  let z2 : Int := (a15) * (b20)
  let z3 : Int := (-a11) * (-b6)
  let z4 : Int := (-a9) * (-b7)
  let z5 : Int := (a8) * (-b13)
  let z6 : Int := (a10) * (b11)
  let z7 : Int := (a1) * (-b9)
  let z8 : Int := (a16) * (b16)
  let z9 : Int := (a13) * (b15)
  let z10 : Int := (a6) * (b6)
  let z11 : Int := (-a7) * (b18)
  let z12 : Int := (a17) * (b12)
  let z13 : Int := (a4) * (b4)
  let z14 : Int := (a5) * (b14)
  let z15 : Int := (a19) * (b10)
  let z16 : Int := (-a12) * (-b8)
  let z17 : Int := (a1) * (b1)
  let z18 : Int := (a6) * (-b9)
  let z19 : Int := (a3) * (b3)
  let z20 : Int := (a5) * (b5)
  let z21 : Int := (a2) * (b17)
  let z22 : Int := (a14) * (b2)
  let z23 : Int := (-z6 + (z18))
  let z24 : Int := (-z18 + (-z7))
  let z25 : Int := (z21 + (z20))
  let z26 : Int := (-z15 + (-z24))
  let z27 : Int := (-z3 + (z13))
  let z28 : Int := (z9 + (-z5))
  let z29 : Int := (z19 + (-z5))
  let z30 : Int := (-z19 + (-z10))
  let z31 : Int := (z16 + (-z24))
  let z32 : Int := (-z20 + (-z17))
  let z33 : Int := (z1 + (-z25))
  let z34 : Int := (z28 + (-z25))
  let z35 : Int := (-z7 + (z17))
  let z36 : Int := (-z19 + (-z17))
  let z37 : Int := (-z10 + (-z13))
  let z38 : Int := (z35 + (-z4))
  let z39 : Int := (z2 + (-z22))
  let z40 : Int := (z39 + (-z12))
  let z41 : Int := (z40 + (-z20))
  let z42 : Int := (z33 + (z26))
  let z43 : Int := (z12 + (z27))
  let z44 : Int := (-z4 + (z27))
  let z45 : Int := (z32 + (-z13))
  let z46 : Int := (z31 + (z38))
  let z47 : Int := (-z38 + (-z13))
  let z48 : Int := (-z20 + (z30))
  let z49 : Int := (z23 + (z30))
  let z50 : Int := (-z22 + (-z29))
  let z51 : Int := (-z26 + (-z14))
  let z52 : Int := (-z29 + (-z14))
  let z53 : Int := (-z24 + (-z42))
  let z54 : Int := (z8 + (-z42))
  let z55 : Int := (z13 + (z54))
  let z56 : Int := (z21 + (-z54))
  let z57 : Int := (z50 + (z56))
  let z58 : Int := (z43 + (-z34))
  let z59 : Int := (z51 + (z41))
  let z60 : Int := (z37 + (-z56))
  let z61 : Int := (z36 + (-z56))
  let z62 : Int := (z55 + (-z11))
  let z63 : Int := (z58 + (-z11))
  let z64 : Int := (z53 + (-z63))
  [z61, z34, z44, -z63, z57, z45, z41, z47, z46, z64, z60, z62, z59, z49, z52, z48]
theorem skew22_exact : ∀ i j : Nat, i < 6 → j < 6 →
    skew22 i j = target 4 4 4 2 1 i j := by
  apply checked
  decide +kernel
#print axioms skew22_exact

def sym30 (i j : Nat) : List Int :=
  let a1 : Int := if i == 0 then 1 else 0
  let a2 : Int := if i == 1 then 1 else 0
  let a3 : Int := if i == 2 then 1 else 0
  let a4 : Int := if i == 3 then 1 else 0
  let a5 : Int := if i == 4 then 1 else 0
  let a6 : Int := if i == 5 then 1 else 0
  let a7 : Int := if i == 6 then 1 else 0
  let a8 : Int := if i == 7 then 1 else 0
  let a9 : Int := if i == 8 then 1 else 0
  let a10 : Int := if i == 9 then 1 else 0
  let a11 : Int := (a2 + (a2))
  let a12 : Int := (a4 + (a4))
  let a13 : Int := (-a1 + (-a4))
  let a14 : Int := (-a10 + (-a10))
  let a15 : Int := (a8 + (a9))
  let a16 : Int := (a15 + (a15))
  let a17 : Int := (a7 + (a7))
  let a18 : Int := (a5 + (a5))
  let a19 : Int := (-a3 + (-a3))
  let a20 : Int := (a13 + (a13))
  let a21 : Int := (a11 + (a11))
  let a22 : Int := (a9 + (a9))
  let a23 : Int := (-a6 + (-a6))
  let a24 : Int := (a14 + (a22))
  let a25 : Int := (-a22 + (-a22))
  let a26 : Int := (-a19 + (-a20))
  let a27 : Int := (-a11 + (-a26))
  let a28 : Int := (a11 + (a17))
  let a29 : Int := (-a17 + (-a17))
  let a30 : Int := (a16 + (-a19))
  let a31 : Int := (-a19 + (-a19))
  let a32 : Int := (a11 + (a31))
  let a33 : Int := (a12 + (a12))
  let a34 : Int := (-a27 + (-a33))
  let a35 : Int := (a27 + (-a34))
  let a36 : Int := (a28 + (-a23))
  let a37 : Int := (a31 + (-a25))
  let a38 : Int := (-a30 + (a23))
  let a39 : Int := (a25 + (-a38))
  let a40 : Int := (-a6 + (a39))
  let a41 : Int := (a39 + (a39))
  let a42 : Int := (a34 + (-a2))
  let a43 : Int := (-a23 + (a31))
  let a44 : Int := (a36 + (a36))
  let a45 : Int := (a18 + (a36))
  let a46 : Int := (-a29 + (a24))
  let a47 : Int := (a46 + (a24))
  let a48 : Int := (a29 + (a45))
  let a49 : Int := (-a29 + (a21))
  let a50 : Int := (-a48 + (-a48))
  let a51 : Int := (a29 + (a44))
  let a52 : Int := (a51 + (a48))
  let a53 : Int := (a33 + (a47))
  let a54 : Int := (-a31 + (a41))
  let a55 : Int := (a20 + (-a35))
  let a56 : Int := (-a47 + (a35))
  let a57 : Int := (-a21 + (-a50))
  let a58 : Int := (a41 + (-a56))
  let a59 : Int := (-a50 + (a58))
  let b1 : Int := if j == 0 then 1 else 0
  let b2 : Int := if j == 1 then 1 else 0
  let b3 : Int := if j == 2 then 1 else 0
  let b4 : Int := if j == 3 then 1 else 0
  let b5 : Int := if j == 4 then 1 else 0
  let b6 : Int := if j == 5 then 1 else 0
  let b7 : Int := if j == 6 then 1 else 0
  let b8 : Int := if j == 7 then 1 else 0
  let b9 : Int := if j == 8 then 1 else 0
  let b10 : Int := if j == 9 then 1 else 0
  let b11 : Int := (-b6 + (b5))
  let b12 : Int := (-b9 + (b4))
  let b13 : Int := (-b8 + (b3))
  let b14 : Int := (b1 + (-b3))
  let b15 : Int := (b12 + (-b14))
  let b16 : Int := (b1 + (-b10))
  let b17 : Int := (-b4 + (b10))
  let b18 : Int := (-b3 + (b2))
  let b19 : Int := (-b15 + (-b15))
  let b20 : Int := (b9 + (-b7))
  let b21 : Int := (b2 + (-b7))
  let b22 : Int := (-b21 + (b17))
  let b23 : Int := (-b15 + (-b16))
  let b24 : Int := (b23 + (-b22))
  let b25 : Int := (-b21 + (-b24))
  let b26 : Int := (b5 + (b7))
  let b27 : Int := (b18 + (-b20))
  let b28 : Int := (b6 + (b7))
  let b29 : Int := (b7 + (b2))
  let b30 : Int := (-b6 + (b2))
  let b31 : Int := (b12 + (b30))
  let b32 : Int := (-b13 + (b30))
  let b33 : Int := (-b32 + (-b32))
  let b34 : Int := (b24 + (-b32))
  let b35 : Int := (b12 + (b13))
  let b36 : Int := (-b20 + (b11))
  let b37 : Int := (-b11 + (-b11))
  let b38 : Int := (b14 + (b12))
  let b39 : Int := (-b15 + (-b30))
  let b40 : Int := (-b32 + (b39))
  let b41 : Int := (-b32 + (b27))
  let b42 : Int := (-b34 + (-b37))
  let b43 : Int := (b37 + (-b42))
  let b44 : Int := (b39 + (b40))
  let b45 : Int := (b19 + (-b25))
  let b46 : Int := (-b13 + (b25))
  let b47 : Int := (b42 + (-b46))
  let b48 : Int := (-b46 + (b33))
  let b49 : Int := (b44 + (-b43))
  let b50 : Int := (-b33 + (b43))
  let z1 : Int := (a39) * (b48)
  let z2 : Int := (a45) * (b26)
  let z3 : Int := (a52) * (b11)
  let z4 : Int := (a53) * (-b17)
  let z5 : Int := (-a29) * (-b22)
  let z6 : Int := (-a20) * (b38)
  let z7 : Int := (a48) * (b47)
  let z8 : Int := (a42) * (b24)
  let z9 : Int := (a54) * (b13)
  let z10 : Int := (a2) * (b49)
  let z11 : Int := (-a38) * (b28)
  let z12 : Int := (a55) * (-b15)
  let z13 : Int := (a58) * (-b20)
  let z14 : Int := (a43) * (b32)
  let z15 : Int := (-a25) * (-b23)
  let z16 : Int := (a40) * (b34)
  let z17 : Int := (a57) * (b30)
  let z18 : Int := (a31) * (b40)
  let z19 : Int := (a44) * (b36)
  let z20 : Int := (a30) * (b41)
  let z21 : Int := (a49) * (b31)
  let z22 : Int := (-a56) * (b12)
  let z23 : Int := (a33) * (b16)
  let z24 : Int := (a34) * (b45)
  let z25 : Int := (a26) * (b27)
  let z26 : Int := (a6) * (b50)
  let z27 : Int := (a59) * (b7)
  let z28 : Int := (-a27) * (b29)
  let z29 : Int := (a32) * (b39)
  let z30 : Int := (a37) * (b35)
  let z31 : Int := (-z29 + (z18))
  let z32 : Int := (z20 + (-z11))
  let z33 : Int := (-z10 + (-z31))
  let z34 : Int := (z29 + (-z31))
  let z35 : Int := (z25 + (-z28))
  let z36 : Int := (z7 + (-z3))
  let z37 : Int := (-z26 + (z14))
  let z38 : Int := (z17 + (-z36))
  let z39 : Int := (z5 + (-z21))
  let z40 : Int := (-z21 + (-z30))
  let z41 : Int := (z37 + (-z33))
  let z42 : Int := (z19 + (-z2))
  let z43 : Int := (z22 + (-z6))
  let z44 : Int := (z18 + (z30))
  let z45 : Int := (z15 + (-z30))
  let z46 : Int := (-z42 + (z38))
  let z47 : Int := (z27 + (-z46))
  let z48 : Int := (z36 + (z34))
  let z49 : Int := (-z24 + (z12))
  let z50 : Int := (z34 + (-z12))
  let z51 : Int := (-z3 + (z41))
  let z52 : Int := (z51 + (z41))
  let z53 : Int := (z1 + (-z16))
  let z54 : Int := (z53 + (-z9))
  let z55 : Int := (z16 + (-z54))
  let z56 : Int := (-z37 + (-z54))
  let z57 : Int := (z55 + (z32))
  let z58 : Int := (-z55 + (z32))
  let z59 : Int := (z49 + (z8))
  let z60 : Int := (z33 + (z59))
  let z61 : Int := (-z8 + (-z59))
  let z62 : Int := (z60 + (-z50))
  let z63 : Int := (-z61 + (-z35))
  let z64 : Int := (z61 + (-z35))
  let z65 : Int := (-z13 + (-z63))
  let z66 : Int := (z63 + (z6))
  let z67 : Int := (z42 + (-z52))
  let z68 : Int := (z67 + (-z52))
  let z69 : Int := (z19 + (-z47))
  let z70 : Int := (z65 + (z47))
  let z71 : Int := (z70 + (z58))
  let z72 : Int := (z43 + (z71))
  let z73 : Int := (z4 + (-z72))
  let z74 : Int := (z66 + (-z23))
  let z75 : Int := (z73 + (-z23))
  let z76 : Int := (z69 + (z56))
  let z77 : Int := (-z56 + (z11))
  let z78 : Int := (z76 + (z11))
  let z79 : Int := (z78 + (z28))
  let z80 : Int := (z44 + (z14))
  let z81 : Int := (z80 + (z14))
  let z82 : Int := (z28 + (-z62))
  let z83 : Int := (z79 + (z62))
  let z84 : Int := (z48 + (-z81))
  let z85 : Int := (z9 + (z81))
  let z86 : Int := (-z72 + (-z40))
  let z87 : Int := (z84 + (-z40))
  let z88 : Int := (z87 + (-z68))
  let z89 : Int := (z46 + (-z39))
  let z90 : Int := (z75 + (-z39))
  let z91 : Int := (z6 + (z64))
  let z92 : Int := (-z71 + (-z50))
  let z93 : Int := (z64 + (z50))
  let z94 : Int := (-z68 + (-z38))
  let z95 : Int := (z2 + (-z38))
  let z96 : Int := (z90 + (-z45))
  let z97 : Int := (-z58 + (-z45))
  let z98 : Int := (z85 + (-z57))
  [z91, z82, z93, z74, z88, z95, z94, z89, z98, z77, -z57, z97, z86, z83, z92, z96]
theorem sym30_exact : ∀ i j : Nat, i < 10 → j < 10 →
    sym30 i j = target 4 4 4 1 4 i j := by
  apply checked
  decide +kernel
#print axioms sym30_exact

def sym32 (i j : Nat) : List Int :=
  let a1 : Int := if i == 0 then 1 else 0
  let a2 : Int := if i == 1 then 1 else 0
  let a3 : Int := if i == 2 then 1 else 0
  let a4 : Int := if i == 3 then 1 else 0
  let a5 : Int := if i == 4 then 1 else 0
  let a6 : Int := if i == 5 then 1 else 0
  let a7 : Int := if i == 6 then 1 else 0
  let a8 : Int := if i == 7 then 1 else 0
  let a9 : Int := if i == 8 then 1 else 0
  let a10 : Int := if i == 9 then 1 else 0
  let a11 : Int := (-a8 + (-a9))
  let a12 : Int := (a11 + (a3))
  let a13 : Int := (a9 + (a10))
  let a14 : Int := (-a9 + (a7))
  let a15 : Int := (-a6 + (a5))
  let a16 : Int := (-a4 + (a13))
  let a17 : Int := (a5 + (a7))
  let a18 : Int := (-a2 + (a6))
  let a19 : Int := (-a7 + (-a18))
  let a20 : Int := (-a12 + (a19))
  let a21 : Int := (-a16 + (-a20))
  let a22 : Int := (a13 + (-a7))
  let a23 : Int := (-a4 + (-a7))
  let a24 : Int := (a17 + (a2))
  let a25 : Int := (a4 + (a2))
  let a26 : Int := (a2 + (-a3))
  let a27 : Int := (a1 + (a25))
  let a28 : Int := (a4 + (-a26))
  let a29 : Int := (-a1 + (-a26))
  let a30 : Int := (a25 + (a29))
  let a31 : Int := (a20 + (-a30))
  let a32 : Int := (a16 + (a30))
  let a33 : Int := (a2 + (a15))
  let a34 : Int := (a7 + (-a15))
  let a35 : Int := (a10 + (-a23))
  let a36 : Int := (a4 + (a14))
  let a37 : Int := (a4 + (-a22))
  let a38 : Int := (a19 + (-a32))
  let b1 : Int := if j == 0 then 1 else 0
  let b2 : Int := if j == 1 then 1 else 0
  let b3 : Int := if j == 2 then 1 else 0
  let b4 : Int := if j == 3 then 1 else 0
  let b5 : Int := if j == 4 then 1 else 0
  let b6 : Int := if j == 5 then 1 else 0
  let b7 : Int := if j == 6 then 1 else 0
  let b8 : Int := if j == 7 then 1 else 0
  let b9 : Int := if j == 8 then 1 else 0
  let b10 : Int := if j == 9 then 1 else 0
  let b11 : Int := (-b1 + (-b3))
  let b12 : Int := (-b5 + (-b6))
  let b13 : Int := (-b10 + (b9))
  let b14 : Int := (-b8 + (-b6))
  let b15 : Int := (b4 + (b11))
  let b16 : Int := (b13 + (b7))
  let b17 : Int := (-b12 + (-b2))
  let b18 : Int := (b11 + (b2))
  let b19 : Int := (-b3 + (-b2))
  let b20 : Int := (-b4 + (-b19))
  let b21 : Int := (-b9 + (-b15))
  let b22 : Int := (-b11 + (b13))
  let b23 : Int := (-b7 + (-b12))
  let b24 : Int := (b9 + (-b23))
  let b25 : Int := (b15 + (b24))
  let b26 : Int := (-b22 + (-b25))
  let b27 : Int := (-b6 + (b21))
  let b28 : Int := (b21 + (-b16))
  let b29 : Int := (-b22 + (b28))
  let b30 : Int := (-b20 + (-b29))
  let b31 : Int := (-b26 + (-b30))
  let b32 : Int := (b26 + (-b31))
  let b33 : Int := (-b24 + (b31))
  let b34 : Int := (b22 + (b28))
  let b35 : Int := (-b14 + (b33))
  let b36 : Int := (b28 + (-b35))
  let b37 : Int := (b26 + (-b35))
  let b38 : Int := (b20 + (-b35))
  let b39 : Int := (b16 + (-b30))
  let b40 : Int := (b15 + (b27))
  let b41 : Int := (b18 + (-b27))
  let b42 : Int := (b40 + (b3))
  let b43 : Int := (-b34 + (-b41))
  let b44 : Int := (b20 + (b43))
  let b45 : Int := (-b31 + (-b17))
  let z1 : Int := (a36) * (b45)
  let z2 : Int := (a28) * (b21)
  let z3 : Int := (-a16) * (b33)
  let z4 : Int := (a22) * (b39)
  let z5 : Int := (a38) * (-b19)
  let z6 : Int := (-a14) * (b44)
  let z7 : Int := (a12) * (b14)
  let z8 : Int := (-a32) * (b20)
  let z9 : Int := (a6) * (b37)
  let z10 : Int := (-a15) * (-b43)
  let z11 : Int := (a3) * (b36)
  let z12 : Int := (-a30) * (-b15)
  let z13 : Int := (a33) * (-b17)
  let z14 : Int := (a37) * (-b30)
  let z15 : Int := (a7) * (b26)
  let z16 : Int := (a21) * (-b9)
  let z17 : Int := (a27) * (-b11)
  let z18 : Int := (-a29) * (b18)
  let z19 : Int := (a34) * (b23)
  let z20 : Int := (-a26) * (-b41)
  let z21 : Int := (-a18) * (b32)
  let z22 : Int := (a19) * (-b24)
  let z23 : Int := (-a23) * (b29)
  let z24 : Int := (a2) * (-b25)
  let z25 : Int := (a9) * (b38)
  let z26 : Int := (a13) * (b20)
  let z27 : Int := (-a20) * (b42)
  let z28 : Int := (a24) * (-b12)
  let z29 : Int := (a25) * (b34)
  let z30 : Int := (a31) * (-b3)
  let z31 : Int := (a4) * (b28)
  let z32 : Int := (a35) * (-b13)
  let z33 : Int := (z32 + (z26))
  let z34 : Int := (-z4 + (z33))
  let z35 : Int := (z18 + (z17))
  let z36 : Int := (z14 + (-z34))
  let z37 : Int := (z26 + (-z35))
  let z38 : Int := (z23 + (-z15))
  let z39 : Int := (z5 + (z37))
  let z40 : Int := (-z8 + (-z37))
  let z41 : Int := (-z31 + (z29))
  let z42 : Int := (z31 + (-z38))
  let z43 : Int := (z21 + (-z22))
  let z44 : Int := (-z9 + (-z43))
  let z45 : Int := (-z34 + (z15))
  let z46 : Int := (z43 + (-z15))
  let z47 : Int := (z27 + (-z16))
  let z48 : Int := (z47 + (-z30))
  let z49 : Int := (-z11 + (z20))
  let z50 : Int := (-z29 + (-z20))
  let z51 : Int := (z50 + (z24))
  let z52 : Int := (z17 + (-z2))
  let z53 : Int := (z51 + (z2))
  let z54 : Int := (z16 + (z22))
  let z55 : Int := (-z24 + (z22))
  let z56 : Int := (-z10 + (z19))
  let z57 : Int := (z55 + (z19))
  let z58 : Int := (z24 + (z42))
  let z59 : Int := (z58 + (-z28))
  let z60 : Int := (z59 + (-z41))
  let z61 : Int := (z57 + (-z60))
  let z62 : Int := (-z60 + (z46))
  let z63 : Int := (z62 + (z13))
  let z64 : Int := (z56 + (-z13))
  let z65 : Int := (z12 + (z40))
  let z66 : Int := (z35 + (z53))
  let z67 : Int := (z44 + (z64))
  let z68 : Int := (z28 + (-z64))
  let z69 : Int := (z33 + (z3))
  let z70 : Int := (z36 + (-z3))
  let z71 : Int := (z32 + (z70))
  let z72 : Int := (z53 + (-z71))
  let z73 : Int := (z1 + (z71))
  let z74 : Int := (-z42 + (-z73))
  let z75 : Int := (z6 + (-z73))
  let z76 : Int := (z25 + (-z75))
  let z77 : Int := (-z38 + (-z75))
  let z78 : Int := (z69 + (z77))
  let z79 : Int := (z72 + (-z77))
  let z80 : Int := (z46 + (z74))
  let z81 : Int := (z45 + (z74))
  let z82 : Int := (z52 + (-z65))
  let z83 : Int := (z49 + (z82))
  let z84 : Int := (-z41 + (z82))
  let z85 : Int := (z40 + (z84))
  let z86 : Int := (z54 + (z84))
  let z87 : Int := (z39 + (-z81))
  let z88 : Int := (-z30 + (-z87))
  let z89 : Int := (z80 + (z87))
  let z90 : Int := (z79 + (-z89))
  let z91 : Int := (z86 + (-z89))
  let z92 : Int := (z7 + (z83))
  let z93 : Int := (z92 + (z76))
  let z94 : Int := (z90 + (z48))
  let z95 : Int := (z93 + (-z48))
  [z65, z66, z83, z85, z63, z68, z67, z61, z88, z94, z95, z91, -z81, z78, -z76, -z70]
theorem sym32_exact : ∀ i j : Nat, i < 10 → j < 10 →
    sym32 i j = target 4 4 4 1 1 i j := by
  apply checked
  decide +kernel
#print axioms sym32_exact

end Identities
