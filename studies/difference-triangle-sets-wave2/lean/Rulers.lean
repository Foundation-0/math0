import Init

/- Natural marks start at zero. Each occurrence of a pair contributes
   one entry, including all pairs involving the initial zero. -/
namespace Rulers

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def gaps : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (fun y => y - x) ++ gaps xs

def IsRuler (k m : Nat) (r : List Nat) : Prop :=
  r.length = k + 1 ∧ r.head? = some 0 ∧ r.Pairwise (· < ·) ∧ ∀ x ∈ r, x ≤ m

def DTS (n k m : Nat) : Prop :=
  ∃ rs : List (List Nat), rs.length = n ∧
    (∀ r ∈ rs, IsRuler k m r) ∧ (rs.flatMap gaps).Nodup ∧ m ∈ rs.flatten

private theorem splitAnd {p q : Bool} (h : (p && q) = true) :
    p = true ∧ q = true := by
  cases p <;> cases q <;> first | exact ⟨rfl, rfl⟩ | cases h

private def every {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x && every f xs

private theorem fromEvery {α : Type} {f : α → Bool} {xs : List α}
    (h : every f xs = true) : ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => intro _ h0; cases h0
  | cons a as ih =>
    have p := splitAnd (p := f a) (q := every f as) h
    intro x hx
    cases hx with
    | head => exact p.1
    | tail _ ht => exact ih p.2 x ht

private def increasing : List Nat → Bool
  | [] => true
  | x :: xs => every (fun y => Nat.ble (x+1) y) xs && increasing xs

private theorem increasing_ok {xs : List Nat} (h : increasing xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have p := splitAnd (p := every (fun y => Nat.ble (x+1) y) xs) (q := increasing xs) h
    exact .cons (fun y hy => Nat.le_of_ble_eq_true (fromEvery p.1 y hy)) (ih p.2)

private def shape (k m : Nat) (r : List Nat) : Bool :=
  Nat.beq r.length (k+1) && (decide (r.head? = some 0) &&
    (increasing r && every (fun x => Nat.ble x m) r))

private theorem shape_ok {k m : Nat} {r : List Nat} (h : shape k m r = true) :
    IsRuler k m r := by
  unfold shape at h
  have p := splitAnd h
  have q := splitAnd p.2
  have u := splitAnd q.2
  exact ⟨Nat.eq_of_beq_eq_true p.1, of_decide_eq_true q.1, increasing_ok u.1,
    fun x hx => Nat.le_of_ble_eq_true (fromEvery u.2 x hx)⟩

/- A rank function sends each distance to its position in the list.
   Its encoding is irrelevant to the proof of injectivity on occurrences. -/
private def ranked (f : Nat → Nat) : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, i => Nat.beq (f x) i && ranked f xs (i+1)

private theorem ranked_ok (f : Nat → Nat) (xs : List Nat) (i : Nat)
    (h : ranked f xs i = true) : xs.Nodup ∧ ∀ x ∈ xs, i ≤ f x := by
  induction xs generalizing i with
  | nil => exact ⟨.nil, fun _ h0 => nomatch h0⟩
  | cons a as ih =>
    have p := splitAnd (p := Nat.beq (f a) i) (q := ranked f as (i+1)) h
    have ha := Nat.eq_of_beq_eq_true p.1
    have u := ih (i+1) p.2
    constructor
    · apply List.Pairwise.cons _ u.1
      intro x hx heq
      cases heq
      exact Nat.not_succ_le_self i (ha ▸ u.2 a hx)
    · intro x hx
      cases hx with
      | head => exact ha.symm ▸ Nat.le_refl i
      | tail _ ht => exact Nat.le_trans (Nat.le_succ i) (u.2 x ht)

private def rank (code d : Nat) : Nat := Nat.mod (Nat.shiftRight code (10*d)) 1024

private theorem certify (n k m : Nat) (rs : List (List Nat)) (code : Nat)
    (hn : rs.length = n) (hs : every (shape k m) rs = true)
    (hd : ranked (rank code) (rs.flatMap gaps) 1 = true)
    (hm : m ∈ rs.flatten) : DTS n k m :=
  ⟨rs, hn, fun r hr => shape_ok (fromEvery hs r hr),
   (ranked_ok (rank code) (rs.flatMap gaps) 1 hd).1, hm⟩

#print axioms splitAnd
#print axioms fromEvery
#print axioms increasing_ok
#print axioms shape_ok
#print axioms ranked_ok
#print axioms certify

def rows_n11k6 : List (List Nat) :=
  [[0, 20, 81, 141, 170, 247, 270],
   [0, 14, 70, 139, 206, 243, 269],
   [0, 10, 45, 50, 182, 240, 268],
   [0, 11, 123, 176, 208, 242, 267],
   [0, 17, 82, 155, 202, 245, 266],
   [0, 6, 78, 186, 194, 238, 265],
   [0, 2, 115, 213, 216, 246, 264],
   [0, 9, 92, 154, 209, 248, 263],
   [0, 4, 46, 103, 225, 237, 261],
   [0, 7, 38, 114, 219, 241, 260],
   [0, 1, 75, 88, 168, 236, 252]]

theorem n11k6 : DTS 11 6 270 :=
  certify 11 6 270 rows_n11k6
    0x606c301145a1bc84264892b8c31d0352cc4a0809e320d83740b17c980148316488068443082f2746e2b4d7370c72c8731243407c5e028002b0000e4cc2c4003043c000822dc87204c62180025c43000190000032c580009c09000120000e06d0001e2d83b03c721e06c174630002e328712d400384420000008c3328804000d636c0e11ce41880038077000ba000a115c960000000009234e3000cf26c4e0000000c000605c0dc22000b90003a23027048003380007400104b8020611340028076200c021446198002947531411334262ac0022c142c08a00000000a437c9514465034d53683e130e626856008e21ec6b04cc9350d9180701f417084e50945016c680a49f01c0c14c3d2d01c28ca712c7a2402d00092190aa0b07c19caf34432298bf0a0bc0c45223c4f310910403f1f82a150bd054d01a40134893154e72a016378bb1002b250792f86a0d8a92387f34c00
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

#print axioms n11k6

def rows_n13k6 : List (List Nat) :=
  [[0, 17, 95, 167, 211, 287, 319],
   [0, 22, 67, 144, 263, 290, 318],
   [0, 13, 79, 169, 176, 282, 317],
   [0, 10, 85, 134, 222, 283, 316],
   [0, 15, 71, 160, 229, 286, 315],
   [0, 19, 81, 101, 199, 291, 314],
   [0, 4, 51, 125, 253, 279, 313],
   [0, 14, 53, 165, 195, 288, 312],
   [0, 12, 50, 209, 257, 293, 311],
   [0, 9, 46, 52, 230, 294, 310],
   [0, 1, 41, 100, 266, 277, 308],
   [0, 2, 105, 170, 173, 280, 305],
   [0, 5, 63, 136, 206, 289, 297]]

theorem n13k6 : DTS 13 6 319 :=
  certify 13 6 319 rows_n13k6
    0x181b0c0451686f210992b8c3224d83744a3b4353c80b3205f2cc9e408201d0c22b5071b81a404980145931d061102f2c8ec20cf135cdc2209d124731780a0d01f384d636ccc0648d2dc00288cf2b00000000208000900021ccb000002c4632d8ce0780000039000e02850b1e000138c11608c0010a37c0f08c433180000000000001885d1ec48010772ace42d500000000e08b414f61b44d2c02225c090000e0007a0009000000000ca0005127072000cd38c2e3d4273ac003c0ea0b4ef00ce2258000cc00438572d061000321988f4341226c081403c2942617018424a00f80000000130ff3e442000fb410000008e00065204472901d218110947629c0d1f4000ec9f000f8000143e83d3a4003b8ba1b0d5368790dc00008532987c440361804f00068104b943c711acd10b007084131188a4200c1590c190f405c313ccd03f870148923790319c5b0a4bc254c0200aa12cb8214bf07010314e6350d9268af310bb0fc931501539ca31a42a0a0913f0a81f816000751a8bd004d2154940aca9394402f9110e8c93f47f3dce834c00
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

#print axioms n13k6

def rows_n6k7 : List (List Nat) :=
  [[0, 8, 57, 91, 103, 139, 192, 207],
   [0, 4, 60, 85, 126, 173, 190, 206],
   [0, 2, 26, 76, 119, 170, 191, 205],
   [0, 6, 37, 79, 106, 134, 193, 204],
   [0, 1, 20, 30, 138, 178, 196, 201],
   [0, 3, 65, 136, 143, 175, 188, 197]]

theorem n6k7 : DTS 6 7 207 :=
  certify 6 7 207 rows_n6k7
    0x1c230fc5b114291dc7d0346124c761f099168060f82211092180282600c0000020800128751ec8124400084972183d09c43198851240000000000000008000065000000000000012000840002e000482400000096014741e88f044592549e02c2d1385f000201a800274260c8000f07f10816134690b0000009c00083000580c419010000545e0006d190000284c11c0000c00060301b05107c00024100943515c9b0003b00041174502686f18c1b0002b23834224942881e1b888008241a0a5068a113c46020140cc0f2900012c620bc87280001581714c0e0dca3170731e46b19c3a0a84022ca7148721e08a0d83807054298131c07e2a00127c552301d234391c400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

#print axioms n6k7

def rows_n8k7 : List (List Nat) :=
  [[0, 13, 62, 64, 147, 226, 262, 280],
   [0, 9, 35, 98, 154, 206, 259, 279],
   [0, 12, 45, 84, 221, 237, 264, 278],
   [0, 4, 34, 126, 170, 235, 272, 277],
   [0, 7, 31, 121, 189, 248, 265, 276],
   [0, 1, 82, 132, 157, 179, 256, 275],
   [0, 8, 66, 112, 160, 183, 261, 271],
   [0, 3, 32, 70, 199, 239, 254, 260]]

theorem n8k7 : DTS 8 7 280 :=
  certify 8 7 280 rows_n8k7
    0x708c3f16c7724c991845a2bc291f460034451d83e2d4062b8cb0887c34492260ca2d0443402803075000002082e198001ec00324650f4cf164811280017c00000d60000510c2d000d50f00012412200160000002c000000010800350212e80000000190113201509cce2e44e27848000da1d00000000000d92b47a0c84d24497000472cc9d000000b0583600034c5e00010000140c4ac2f87f2409621820130b21a8002f400010690988528800000000000012c630000a0648f2540035c00210570d4a10005d1cc000aca52e00006079000ab304001a0301b4000d0b10006c300002901f270a7000b7000620007e094c32240003c3b04c8e2500005cc22988826c000dc412f0c700083334aa1ac030a8023740021cb01442f3701b0d8330249a020bb280b60e8671406f14cdb118d21b81a07856100c61c85c3308b1482427c782fca337c382a01c2284f3785400439230c4074a91c4e01c0553140e23400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

#print axioms n8k7

def rows_n12k7 : List (List Nat) :=
  [[0, 16, 130, 221, 286, 296, 390, 421],
   [0, 20, 167, 214, 272, 309, 396, 420],
   [0, 18, 52, 100, 222, 355, 393, 419],
   [0, 11, 110, 172, 238, 335, 388, 418],
   [0, 13, 90, 151, 243, 349, 392, 417],
   [0, 17, 44, 162, 264, 279, 395, 416],
   [0, 3, 72, 184, 191, 369, 383, 415],
   [0, 1, 86, 141, 212, 305, 385, 414],
   [0, 5, 40, 215, 282, 361, 402, 411],
   [0, 2, 115, 123, 283, 332, 391, 410],
   [0, 6, 39, 232, 313, 364, 387, 409],
   [0, 4, 60, 88, 158, 344, 386, 398]]

theorem n12k7 : DTS 12 7 421 :=
  certify 12 7 421 rows_n12k7
    0x1c230fc5b1dc932bccb344b539d0347d09184ed0347d494e6114292653b3b022249410f876408064205a4793a328d02b940490b41f098180281100c0009e3c92a2b400128b30011d000f13940000123000eb0f40000000274001d52900000001392e8001253f0014610c7b164000010100107000d6209454a05f000003c000138000000000000470002e54a0846648800324cf1208100000355492e00543800134000480009c004480400144400e44180b244653a90d00127368200000a00111000860009000097000112000000148130a20b82600000000002586a000d91d0ef2154d0005800000270002851b2f87a0b54c17921190c10003c00c9b350004306938c1f000c8338e9440000003202442000dd000162f484144f600025498c02b000000b23d54b2f0ab000312c46d000bf4b8003b88937057140470550b07810000d81a08f1750f001380000f4b53e1fca51cc6c22035090f4254000002c31ccd0007929c000640013d2c290023e463454d306c343fc4b414f82dc9a280a63f808410b60dc5637d14000870ac180009f0003b171431ad310c01a36c8303872001370d8c63313d1bc414acde3dd171e00005130000aa35d472c08b3cc6704c53000621f9364582f0013c3494f1b83a4bcfb44c460a8c34cc8e2294e3e8e2468520cc003a040480c4070703814225054230384c9342a01d460392340128cc21c550154173f10a2ed19385352a4fd31400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

#print axioms n12k7

def rows_n14k7 : List (List Nat) :=
  [[0, 20, 95, 177, 285, 433, 461, 496],
   [0, 22, 92, 236, 349, 399, 464, 495],
   [0, 15, 55, 208, 220, 430, 460, 494],
   [0, 21, 100, 206, 326, 335, 467, 493],
   [0, 11, 58, 162, 331, 387, 455, 492],
   [0, 17, 111, 213, 300, 369, 466, 491],
   [0, 10, 59, 140, 322, 438, 457, 490],
   [0, 5, 67, 251, 308, 429, 453, 489],
   [0, 13, 93, 147, 192, 302, 456, 488],
   [0, 4, 142, 216, 254, 414, 458, 487],
   [0, 16, 77, 247, 337, 420, 468, 486],
   [0, 3, 89, 128, 174, 371, 462, 485],
   [0, 1, 43, 119, 127, 437, 451, 478],
   [0, 2, 53, 270, 277, 348, 465, 471]]

theorem n14k7 : DTS 14 7 496 :=
  certify 14 7 496 rows_n14k7
    0x708c3f16c7724caf32ce740d1f4ecd1425411f4b5115575740d3b4990a4615cd255e51e168925c8225e13a0183e501022b8e61d908329245595c260d02d0601107c3b02803000128ad5555b58882014002e83d324b300000000cf000d60011d0017e0000010d0102d7d001074a96100000125230b80004800084b9205463c960198004a400000001d4d500000000000009e2e00009c7b120005142d4e4002453f19411000003c4d400000598005280027400000975a4be0817100177438004a0003d800000104700016549001651d086200000985800168000ac4887a059642f50d0005f000b2535673d4c80b00017800338e500090000bc000f95f00021400000003ad4c1a84e010152594400000000a25c0005d8511fd0c4496f0017500000028f82dc001a5270c89c0ac14001002844d31d060000046ccd000005211134c504b8da0001f19000454004840000031000632117b0004c4b43c000005e8ff0002523d050644f3c03b0005710914000d9608000011052c9560585104e42940f26d84000fb174d2000bb374003a8d800c18001384b0004f92620cc11b4a411c000c073225130006f024a03d0fa118001e4004c41738c353702a000fe1b0ab0010400000300e90006e4c0b11a1375515a4f48861ca736c6754d59618bf0d14f0bd0b238f7000130006222c7e0009a000563bc0029837008943881e5392b4d80027d3c50d5f4bc0e2d8e8171804695e0210a45c0060c2428c8a319330d85306ccc480df2a87235c870e8ee5b8c35d0332c1321e1473cd16549585ac405090f230e007054310fc0e0524601a5b0702a0de5401d1540130934235190e56a3844b1c4a91ad635fd88314fd4d56d54400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

#print axioms n14k7

def rows_n8k8 : List (List Nat) :=
  [[0, 12, 32, 61, 163, 189, 321, 373, 392],
   [0, 7, 76, 97, 182, 242, 355, 369, 391],
   [0, 8, 38, 134, 254, 299, 333, 372, 390],
   [0, 11, 88, 93, 146, 230, 308, 374, 389],
   [0, 3, 119, 167, 191, 266, 320, 371, 388],
   [0, 1, 95, 169, 206, 307, 354, 377, 387],
   [0, 2, 64, 110, 250, 300, 342, 367, 383],
   [0, 4, 44, 200, 227, 255, 314, 370, 379]]

theorem n8k8 : DTS 8 8 392 :=
  certify 8 8 392 rows_n8k8
    0x80b0501d0982f0c327c333805739c0f4107b2ecc242c7301c4f25d030ac9e37d0a398561e8320381500000000000a8ba3045d00000000310000000000000de050e500000000004445c138000680000000001101540000000018963b400274000e5020001900109034722e4c0000003b000204dd134e41e48616c3e0e0c91500004c000008000000000c8214000dceb00000000003c83d0010f294000009500000270001681831c3c3c4624044c000a4420dc000e30005300000228290000000061000ea0c000000f00007107889400000000041c002a87f1e0ce0005921000000c64381d108cd000b82fca90840028cff180002b9060000000000250ef0149b104e93302043428348ad45800030000bc0010000345152dcbe24c3617c9a01088000002341c0490c000002a11a02c00114d0288700ec8c4647e000ee000cb20c661dc4b3d81f044002b017110520011d000b10005e248653d4994711410c00314db000e2000352c0000001633c0029c0009c582d8bd1bcf41a42e0006e460000e8873e47623cd51908b1d4262acc41a0a108cd40b4b33e08e47cda000e100c3f46c7d1ad1e44caf208222c8f3028a034ce818cfe000f73ed051a84a328470006735c0200051041174481b3e8a6358480d0090906c2d0fc24046000011b4d848049094001f0fd244d92d400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))

#print axioms n8k8

def rows_n9k8 : List (List Nat) :=
  [[0, 16, 93, 95, 249, 391, 392, 429, 446],
   [0, 12, 86, 144, 194, 274, 355, 426, 445],
   [0, 10, 106, 179, 219, 356, 397, 421, 444],
   [0, 11, 78, 138, 207, 277, 341, 423, 443],
   [0, 7, 94, 133, 317, 400, 406, 427, 442],
   [0, 3, 34, 119, 162, 327, 357, 419, 441],
   [0, 4, 52, 103, 164, 210, 239, 422, 440],
   [0, 8, 57, 123, 155, 272, 328, 425, 439],
   [0, 9, 35, 256, 261, 289, 361, 424, 437]]

theorem n9k8 : DTS 9 8 446 :=
  certify 9 8 446 rows_n9k8
    0x80b0501d0982f0e0410c34a0e727c570cc7b42c0f01d2f25c2b40d271ccdf13c9e2ece6428c24b8320387a15800000003249600000001350009527400138000000027006014004d0ed15400320000011100000000000000d0300000000000ec00110000002040000000498000e4002e84d0a8c10552d06800000a500054200000c4001c8380005d3c814000192900000079001022e533000c031cce001093c4002511617000000a30009b2a800000a221800001150f8cd04c1206017000a93180016c0049400000002151a0003d0012c348001c4f6000292a10143d190dc0029c78189081fc3049000000f534523001320012b1085a010004a800000000006100000378cc0008a3940002c41000f9000000013119800284004c000130600008943800000f80f0dd14ccb1c0e445000210653ec001f80007877340280000000000000363ac00000a63e82f4e81d12c6417d3e000004600011400149394748d33cdc4f4b8100e32fcea0001140016470440000044d4141c8c000270701b0000020c6f18cf05008824c2e0003b1f4c51d89a2b8003fc00000002dc0045cbe418d5164e947cad000353bc4a4e00036c8f0013c3890d4785100c92008d4000472b06926426310d72ac8e10c3f0286e025433d02d1613f11887208001d50c1a08b508d63b87c000343f91b08423000da3a03a414e11acf300000328b119c5e28020088b3488b64dd122f4d33dd3b2c1290006a1b0d82c890120fc090012d120510251b449484fd244af4d8d92d41007c00
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))

#print axioms n9k8

def rows_n10k8 : List (List Nat) :=
  [[0, 14, 56, 111, 281, 329, 370, 472, 496],
   [0, 17, 69, 152, 157, 220, 380, 474, 495],
   [0, 8, 74, 149, 242, 258, 390, 469, 494],
   [0, 13, 46, 127, 285, 349, 406, 473, 493],
   [0, 11, 38, 96, 230, 342, 419, 470, 492],
   [0, 12, 84, 137, 213, 313, 384, 476, 491],
   [0, 2, 49, 119, 266, 326, 425, 487, 490],
   [0, 6, 34, 139, 200, 353, 435, 471, 489],
   [0, 7, 39, 98, 193, 294, 449, 475, 484],
   [0, 1, 45, 123, 261, 298, 444, 463, 467]]

theorem n10k8 : DTS 10 8 496 :=
  certify 10 8 496 rows_n10k8
    0x80b0501d0982f0e0410e737c573992842c0f27c7b30c334bcbb49c2b1cc0740c9713d2e53153428c252d521587a2780e0c800444a5000000000049800204004d54a5452d3b415000ec4413440800000a400000424002003937800395590005d25958000140000000000001330009d324720e0000000043c0055c00000aa170001e4c80004e000000013a068ba0005528c2a000004e4eb000a9000c13c806000f100086000000c4000647f000000000d000ce404004e1161c400420851895e0f8950015d334420007800000001152700001400000dd000e42a03d57061438001045b030132e4000dc0000000000f0000a21f800300c7001495411400125000004f800468004b0001c0000013d01000210d23a8001140004877464000000002cdc000e3344ae5214f0604d0013c4c844558660005400000330a7000000004c180ad1f400000694605300000000943183c19400044f6100833d42926c173a555079132e0001a0000008a3bd62000000c1612fd00000000013700107490a1075412b0890012b0005a5800050000000d5000cb56c000000034016594590850d590f9350003e0433d0820a0004fd3145c270d8b112c643b9630008d080001482f3fd5a2dd1d0b8a64186700000314b01bc232f88c51d4e2200036d1c3880011c76000ab00c0017c0035c004306b000224eccf3dd23028934d846178d64a8000703523c00268b60d11b1f0001a9542bcca1604a2ccbd34ce80983b238513ec870fcfa448f34c0a022c020411f3102d2c8003681b3846e5194d0000907c004889257d1e50cfe1d5290000000105265421b02459cb4120905992009463360011b4b52440051049484fd0e9683f0d951400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))

#print axioms n10k8

def rows_n12k8 : List (List Nat) :=
  [[0, 24, 106, 121, 245, 258, 313, 469, 507],
   [0, 14, 42, 58, 159, 286, 293, 391, 557],
   [0, 6, 51, 135, 147, 328, 423, 542, 569],
   [0, 37, 109, 118, 212, 324, 355, 416, 571],
   [0, 4, 115, 132, 171, 189, 357, 358, 576],
   [0, 2, 49, 163, 285, 314, 376, 541, 577],
   [0, 93, 116, 179, 182, 315, 384, 548, 581],
   [0, 67, 88, 131, 142, 326, 409, 535, 583],
   [0, 5, 107, 153, 178, 361, 426, 549, 584],
   [0, 34, 87, 113, 172, 191, 316, 368, 585],
   [0, 41, 73, 149, 325, 347, 424, 578, 586],
   [0, 10, 50, 120, 250, 270, 350, 410, 440]]

theorem n12k8 : DTS 12 8 586 :=
  certify 12 8 586 rows_n12k8
    0x1705312841000380004bd6f2f09830c000009f1d00014000000000000015c0000000000000b000000000000054c0049cdf000005dd2e0cc4f2ec00308005d85640c7b0000000000000c9000000000000000000000005d0010b0e4005f4000000000000020005f00000000000000f9590000044400000c817000000e7000000000003c0000000000004d400000000015e0000001d0a000003b400000812940000000000003980021916000000000044000038aa0013446994000006080000062000ec4e99b60400001260016e138664b4000000015473000ce5880000193408001853e2b915000f20559a3d8420013919565464000ada1000002c41a000de5d400000001e8cd0c8ba000c10005b4f4003c54b000f50000005000495a0228972592c1c89e274005ed920e0195b4000000000109001990000000000001520f400000000004d31d015b0710005443da64cc790014a374b9018c000000000002017400000000000019f0008500000000000a8d2395a5034601e0292e1732fd51560000c514168646017a4e0301159159ceb460f9318473541e6199842005474d157532615790dd900853c2347f01036290a31a5976250e210c50f00c3e041621a455c3b350a92a01d504e402d9e2ccb45a08f1f86833070080004713704c833c089570f435d9d3a97f3ed6144c2317c18525aa255402b4ac271174ecdc18c0036d245917e1dd1f4ad48251ad2c0af26c48358fa2dd8b2f9a90a143540222418a48c1232da35ad2a1306b0bd602210014dac0454f05cef12c403cc933fda21489a0fd1e58c16508ca00d8f1a86f0d4da248c451c87265961b97248802111561f5290e9a8610460285919c823648c341af38cfe518e25545846c091d9ab5395b61d7841ca25a8754c59c3dc1c3f4e94fd063a0d3239ae5682729ca107d0d535661298e2d9202f5301442e430265a595298241b4d8511453f17122db033c2d1b1544d80138583415a757cab280340402506c5e4498d1f18c10c49484913b8b52c800
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms n12k8

def rows_n13k8 : List (List Nat) :=
  [[0, 2, 72, 126, 160, 281, 298, 327, 395],
   [0, 28, 33, 51, 216, 290, 352, 515, 523],
   [0, 38, 125, 141, 256, 332, 409, 529, 538],
   [0, 123, 228, 253, 318, 387, 530, 531, 566],
   [0, 47, 66, 175, 227, 359, 535, 567, 580],
   [0, 63, 220, 250, 328, 372, 526, 565, 587],
   [0, 12, 60, 71, 252, 343, 539, 581, 588],
   [0, 24, 67, 202, 266, 321, 358, 507, 592],
   [0, 80, 182, 222, 355, 396, 492, 585, 599],
   [0, 21, 185, 211, 267, 351, 496, 499, 600],
   [0, 83, 98, 210, 260, 378, 484, 595, 601],
   [0, 27, 113, 263, 344, 402, 433, 549, 602],
   [0, 20, 95, 99, 342, 399, 493, 593, 603]]

theorem n13k8 : DTS 13 8 603 :=
  certify 13 8 603 rows_n13k8
    0x6e1945c14c4a000000005bc006dd0400000000e02f00049c006fc0037c9854c00000e766c006f800000003990b25c742ec000000000000000000000000000000000000064c000000000000000000000037850000002580027c001cc7213ced394ba444c30b19a3b09e4bd773c8000aca500176000f1001c540c004b9ca5f4c22905752dc45f14a0cdc96d926158396849d0c8000016e42838000003ad5200000544006f43e0000028cf0000000003d304000000000000000000000000000000000000000000000001ec000011000000001a00000064800000000000000000000000000000000000004d400564001752d000001387a1e5992a85c4d1915d4006d5c318925021c803ca960916578611c57b6040000000000006f16d4e80066000000b9154000000032400000004e400000a82550200000490002b82a52400000000000032190375b4618ad69881338f6615095884d391503d4b801d1a03831055bb4059f0dc7065d2c335582189c55d33300ac108c7455c22007f0f1c7104064200d5d0542880043c296795d3d1a55705b3a8660157a03085210cc4ad80194ef4753806860521002fc7863c307396c349aa0d84c0510e1bcdc734b75948a7054f3e53e71907464e30ecf8345960791f115616753d5806e2501311184625232c4b60005362028355322248851d6b048b0168696a5d1504ff065ad434d01a0f71ddd0350e917d4e5002f2f91c518a70d5223b89b235065ccaf24d374c41811da46bd7f075560e94d11979284041f80b2f51405cd3190c67319c479646b00058c8c22d2a12d5b68c1c4f040430834d8ab164761ac9a5c8031280a1b4cb06c6a44d8362dae1782163978629d3280c550d871d567149295a1d26cd6a08d3f6c9cf509183cc7d6a011145954815f5a555689216e8ca19c636e43f0000236c0921c243f892209122d44335cda389a772d5a45c106c0a609d7e3ece1244202cccf414fa4ed303584946c8f24016098b26acc408825635541f0fd0b8d8515b12643407c585c5442d0d93a1d41b0483f18c0b5c05980123800
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms n13k8

def rows_n15k8 : List (List Nat) :=
  [[0, 24, 159, 272, 483, 590, 648, 699, 734],
   [0, 21, 133, 161, 282, 511, 636, 700, 733],
   [0, 25, 188, 345, 389, 656, 664, 703, 732],
   [0, 14, 85, 105, 297, 506, 666, 697, 731],
   [0, 17, 96, 237, 340, 423, 670, 693, 730],
   [0, 10, 69, 136, 274, 529, 672, 687, 729],
   [0, 12, 106, 214, 360, 510, 558, 692, 728],
   [0, 5, 80, 179, 290, 385, 637, 686, 727],
   [0, 6, 72, 128, 315, 469, 543, 688, 726],
   [0, 11, 54, 131, 300, 553, 655, 695, 725],
   [0, 16, 89, 193, 322, 349, 674, 706, 724],
   [0, 2, 139, 232, 410, 520, 604, 704, 723],
   [0, 9, 55, 171, 335, 449, 550, 705, 718],
   [0, 4, 82, 127, 180, 403, 627, 689, 715],
   [0, 3, 118, 265, 266, 417, 504, 694, 701]]

theorem n15k8 : DTS 15 8 734 :=
  certify 15 8 734 rows_n15k8
    0x80b0501d0982f0e041128531706510b66d2f30db81ece77715327c3378c0f6fd7715d6f6dd9313d9a8002b01e071cdbe52dff25cdf8197676d272ed03789521e92e428e60c8563089e0396e000ba5649600000000720004e714c1000c9001750004d5293527479001c40000644481001510000056000154004082a5f4a57a5091500000000768860000d784ed00000000c85f1340c4000008000000000007a1100019231d9955c390013a290000015e3388500005001ee000ec5eda1834001fc00000000020c054a30003e00000000000e00c6815d001ed21139000de43c000000052400335b600116728e579c5d499506f4140f4004b4cc7c9c900000608002e400000000015c00000001913019800000170f2604000a4dd7c40045471001fe0dc00815ec558e40000070c002a8786983004c0000000000000100060000000f10005b0f000001a54cc004945a0000067c004b01a000c602d14000a934800000eb108006d4007c0000000000000001bc0000046a128588a2a000048008461506400588002555b1f800000417f4004e204344004f990001970009c000ea7658620c89780d04c919585c232c00000ae1300018a0b4058573800679087203600018624004f5a4001cd220f6000000005300000000dc0006162000580402b5840003b5b4e34600012cf01991d4dc9400000000006d0005d0f5000ac00000289bb61c1126d6c798521801700000490656a9f517c004ac002c573438000000047148828001c0ef001a9000000010053da3001f441e191dc28001c1001c7861eb190b800003674b07440018dfc7ecbf80e020bd7a00000505d033ce957d1b078000000a2bd55000a14c400000008421424c00000005e58f001960fd3c00000235f37bc450009a500f90001d730db0007d0590d21c0000113314006b4e2164d5000f486c00001a85ac822321a1104a4d8a7001ac50cf8001d83fda25c9df00106001656ccfb569d300000071c6145ba09c8b008d41617f7493b0020f84cf30d609820ee5082134d642802e638ca654b7024fa0980051c005f92375cbe10c007792a0e94e6bdfa001c0805cb0402d449a7080e806cda1bd782996373dae431e511c9245ce1670001d91f5a9f785c231b9ab2add6000fe265dd550694153f5c5221d5672d86b3112923c46001f6000b32f41f35d306c9467a8000898b478f71a1b97905e534d8481661a9442d0fc090901218a239681b03460df8124012c8000947c6c18c245693586d750d9514b56c467871213f5d57e58d83800
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))

#print axioms n15k8

def rows_n11k9 : List (List Nat) :=
  [[0, 11, 40, 54, 148, 173, 317, 325, 439, 622],
   [0, 4, 127, 153, 194, 217, 406, 415, 472, 651],
   [0, 1, 56, 73, 151, 161, 371, 482, 614, 653],
   [0, 42, 126, 142, 244, 368, 400, 469, 649, 654],
   [0, 2, 130, 174, 205, 369, 414, 485, 625, 661],
   [0, 6, 59, 163, 197, 328, 363, 431, 615, 663],
   [0, 70, 98, 147, 159, 346, 365, 471, 606, 664],
   [0, 3, 112, 139, 204, 219, 362, 441, 627, 665],
   [0, 50, 83, 96, 170, 366, 403, 479, 660, 667],
   [0, 47, 99, 129, 192, 214, 360, 422, 650, 668],
   [0, 86, 110, 207, 227, 361, 382, 442, 620, 671]]

theorem n11k9 : DTS 11 9 671 :=
  certify 11 9 671 rows_n11k9
    0x72c000019e5c400511173a94c2f570314003c8000009018c6b0d99d23c000f80000000000000000000000000000000000000000000000050c002f14b31009699ca000005e4003a4621a898045783c40025d16000f96940000000000001c8000011f0000000000000000000074d800001800078000005fc000000000000618006b41e0012600185000007680000071000f80000054c006b000000000000000000000001dc006cc000011e001d200000330000009f0015900045278006c800000004b00054800000a5001d900125290004c4000007d000ff0004b62c0032c00000810018a00158348002ec0030c611a4005bc00001b80002300035454002383d00104001e01f000578004adb7140d7001bc200fe3440009c004c162001e5001c9508000214a001bb00054000003a0005dc10258703c0005759c000d600103000000d0ba77cc20f0aa1d961000332a4005b83b4748d05c000017e000007900000000000000000007400611c800000000000000069000490f7180682e48c3056d4500039d4171d9b524953bdd1328005d800000000000000113110002740000000000000000042000001d81ec00544e628c9401d2a6acee1fd7d12935019751bc0f68d2f341e9625bf60c0e0a8f65955763d0b4e0750b1d04718e6c4db089be7b04341cae058c95f0842b4d51084f0551b73c9c001d7071823d4fd48c265919206c496a9347a0a2644da14cb11210a759502c122379c115c8b20c9b4dccf321eb57059779026210d6c1b67b9c0718a12a167559601387a501290c94878d9a0e84d3747e351ba7152e2e13f3009351cfc4a05239587338314e9993b439145944b5662cd0c0b40064cb2169ed084e0774b7014bf2196c081b5689013ecd33900d17c674495b3b0a7789dc0c025178660e004445b96842457c8a738df4f8f4031464e5e105085400b6660be0bc894cca60dc29735740689a754d96a42b6353d209c45141353d361b8f3418a02b09265d107516b1b4196a14e00041468745edc36bc915a9a079d5558c734659031d81174653710f2bd0910056550476b9bd485ea38d3b1605c190033ad9f7bd694810e65973360c602c881180221d68630e1414fa5c8ab335a7029185343f07dcc131b4799db4c9c21b099568125e9270047915428654e22d02e4f0b516c00
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms n11k9

def rows_n12k9 : List (List Nat) :=
  [[0, 146, 193, 301, 350, 388, 567, 575, 607, 646],
   [0, 6, 136, 151, 337, 411, 491, 512, 659, 702],
   [0, 2, 52, 68, 292, 319, 475, 649, 652, 719],
   [0, 86, 90, 230, 253, 335, 437, 578, 663, 720],
   [0, 84, 215, 256, 436, 456, 595, 609, 664, 724],
   [0, 56, 98, 222, 276, 398, 434, 625, 718, 736],
   [0, 24, 61, 259, 294, 393, 419, 648, 665, 737],
   [0, 28, 120, 237, 282, 425, 476, 661, 714, 739],
   [0, 114, 311, 316, 399, 480, 615, 679, 712, 742],
   [0, 12, 46, 264, 293, 341, 416, 474, 639, 743],
   [0, 59, 121, 132, 324, 418, 494, 513, 631, 744],
   [0, 13, 44, 109, 323, 430, 626, 635, 738, 745]]

theorem n12k9 : DTS 12 9 745 :=
  certify 12 9 745 rows_n12k9
    0x7e1cb6797100000511f745cea00000002006980000000000007fcbd000000009018ce91ac000014347d70530000000000000000000003681c00000006b43e002060000000000000000014b74c0000000000f25bc0000126000000000000000000001c800458bc23cf1508000d40000000000000f4621e06a185151a4090000000000478c5674f90020d7d898528007289f83179695f53a11d769fe000f854c00000005b8007f5e0000002ec0002000001250000000071001781c0002e9526b00081400000004900000077002041d8c40008e25c0001c00279d2000003c000018455dc0000000000000000000000000000000012c0000000000000000000000544000000000000000000000000000000003de0b30c0011000000000000082800000ff72434309d93304a0003c00000001595d81177c00000fe001c8000960cca50009d000000ec00000000016d6cd2c561411819c1a00000000000d22a80000000001a40410400000578b9001d106000001b832d4900000000004c5030000000000234b8740e72915d601f403dab1f586501571be12039e5451c77f19b84417000000c8a9000d11d52b0e9a33f5bc5fc815b0e652185470ca44dd8000004a805002032b80000016778c9570ef000436c81575cc14c1aa46d7e0017514000611dd1247c73d231ed501092f340c025404408a3271b70793562cee6684833d080c4f623000201220e47f688ad6fde92a1c67cc4f8250717d3819d6b8596262a105a9fb002157901d53d7d83d0b00cf560dbb758236a5126645e15066584d7001dc5d10a2c53f6858980800000e51041c001340011a704db1b81b739985958f0004744427088b74cd4722da01d1ec250536a13726c842b00d3206d559644f960464004858e7b88a4d8d6418b0084736f8e431ced099a7081882da087a0fc15db1518da288008500c75573100ce635205ca130515b009db4245978d550944658ca71e8006d8cd090f420cfb13882354bf001e25f05624cec701822694e001293510104c7e02c4d365b00c00000000160010e092568b32bc99360007ac2f631286e9c52f83737800648004b8f36d5007113d865ed53400381697be184361b7c81283800285c2868ab148004b4e3645fa79de143145000894e97b068882c8b5604a661c510a9676bde66e44c7353b0b0863745d21c6580590651cc440e170dbd2d0e237cfa5985c57c64065b402997551f1168eb318290b41f4610549d9f64c2b7e5956b93c1e5325a10f28000154d37a90e4e46c0fcdc7c1967500085c288702e5e8912145b00000
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms n12k9

def rows_n16k5 : List (List Nat) :=
  [[0, 26, 101, 170, 232, 267],
   [0, 29, 102, 156, 234, 266],
   [0, 16, 173, 193, 220, 265],
   [0, 18, 117, 138, 225, 264],
   [0, 24, 84, 189, 233, 263],
   [0, 6, 151, 201, 214, 262],
   [0, 9, 58, 181, 219, 261],
   [0, 12, 93, 183, 223, 260],
   [0, 15, 91, 200, 228, 259],
   [0, 7, 64, 176, 222, 258],
   [0, 4, 150, 202, 216, 257],
   [0, 1, 71, 187, 230, 255],
   [0, 10, 129, 162, 227, 250],
   [0, 5, 94, 180, 236, 247],
   [0, 2, 141, 192, 226, 245],
   [0, 3, 103, 125, 221, 238]]

theorem n16k5 : DTS 16 5 267 :=
  certify 16 5 267 rows_n16k5
    0x141408c321045017c6e1f48c26c542a8ae27c63240b909c723203635c8136ccc024bd114e6060c73a8131000432ca92b47c2e0d60c4da1b48b39422178e92f09a23c4f2009e1c462110530d40805c26198991387b0009d0000014893084d5000d90fc002a0ac1fcb11b000174c6120000948a32800080611c003238841d40c10c1b000b7194002c092090120000033cbb1349811c000e49c14407000ce350003603020c003b4000001a02c742d8000583b39000190e8300342e8ec0bcaf000003bc9115c1d2083828800118de38c11008e70ccbf038ee000c51ac2a1e873324c20e8cd3743e000951bc680001c1dc7e0184a0542c29cab028b3344a1304891580d164422185c234d029019380a0370551805a0a4940b4492c869294760f0671e09603cdf2f81e21c4b040850ac012d03d30ceb0dc283842e3c01f1e4a31606a348b516c002204c31097388d329800
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

#print axioms n16k5

def rows_n17k5 : List (List Nat) :=
  [[0, 22, 71, 185, 239, 284],
   [0, 32, 148, 203, 250, 283],
   [0, 11, 95, 205, 232, 282],
   [0, 23, 92, 190, 242, 281],
   [0, 20, 108, 159, 240, 280],
   [0, 24, 83, 206, 248, 279],
   [0, 12, 78, 174, 235, 278],
   [0, 7, 63, 188, 229, 277],
   [0, 13, 173, 208, 238, 276],
   [0, 19, 128, 131, 246, 275],
   [0, 2, 72, 154, 228, 274],
   [0, 6, 93, 215, 236, 273],
   [0, 5, 62, 175, 254, 269],
   [0, 9, 85, 138, 243, 268],
   [0, 4, 101, 201, 237, 265],
   [0, 10, 117, 151, 241, 257],
   [0, 1, 134, 178, 245, 253]]

theorem n17k5 : DTS 17 5 284 :=
  certify 17 5 284 rows_n17k5
    0x5050230c8411405f1b87d2309b2a89f09c722e4c82b86335cbd2040936c453303639890150b83d4f9060132f04f3a88b3d0f831c31394400107c358a9178cb368223a4ad1b49a23c9e2005318871098440d417020002a07503000000002b07b3004e08400048a23546600000364571fc25000bf000300e46c0a80000c0033c521c0b1000f33dc002dc5d1e848058bb0000b0d074158de01c610007e0fcce194a1000990009d390380001124c00000952c0003a0ed10cc60a4dd06cf23d847228d132889000001ccec154af128a43f09238c152500a2f88e3ec282343e39cef340682101a350dc0383736064080c229c2f0ecee1dc422ac0031424134a01241d3045c0b0c93f8a3164980089c0cc863f46020ce01acb619c00144b32e86f0640d3343a1182d01878070a503cfa1a4581d84b0f0872d0df208eb0781016885258e10ac003484c0b8012c83d22000000f030c001e45b07ce2310ff1a8a62d4d3244973c400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

#print axioms n17k5

def rows_n18k5 : List (List Nat) :=
  [[0, 29, 88, 227, 262, 303],
   [0, 24, 85, 172, 258, 302],
   [0, 31, 113, 197, 268, 301],
   [0, 15, 109, 190, 250, 300],
   [0, 13, 75, 219, 251, 299],
   [0, 25, 78, 192, 261, 298],
   [0, 22, 90, 181, 254, 297],
   [0, 17, 96, 201, 256, 296],
   [0, 19, 65, 212, 259, 295],
   [0, 7, 125, 228, 249, 294],
   [0, 3, 216, 226, 244, 293],
   [0, 8, 115, 142, 253, 292],
   [0, 14, 135, 140, 257, 291],
   [0, 1, 58, 64, 266, 289],
   [0, 16, 54, 211, 263, 283],
   [0, 2, 100, 170, 271, 282],
   [0, 9, 102, 158, 255, 281],
   [0, 4, 133, 222, 252, 264]]

theorem n18k5 : DTS 18 5 303 :=
  certify 18 5 303 rows_n18k5
    0x141408c321045017c6e1f48c26caa2e49f320cc240450d8ae35ce63d4ea1c8182f48118c09150f9394273a42236cc732d043580413d081f0132e06d3d05e2a5031003122d07368f82b49a2f08f278801c444098530d4170206233c843788a00c993444827502238570fd0606c98030002707b35400374ce1984300000000d01b0750000708400364831fc4e0e4300002a0000000070158ed174003f0002c4470d00b068123b0e424ce814825000650000000074184f3370c00a4003ec00308b33dc162080000046000a80e0b7028b0000002d8ac4040042c1d41400000bb224923f8bf2e8004288d3046829c55080ef2c83b0bc002ac591cc2c244f23b8e3000e73f46b1dc333d8001905c424020641c04428218240dc4a1bc4d2880e0f80019ce00aceb16060290951e8c6328420543a018c5324fa1d8d4144df0003c2944b2147e2581e1a50d03c782d0d816887034c30b44907d0c004a12bcff130103485b250e11e4a31a8d30b8b50f50e3c0a03c4a6220cd2f90025ce231000
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

#print axioms n18k5

def rows_n19k5 : List (List Nat) :=
  [[0, 36, 98, 174, 281, 320],
   [0, 28, 84, 208, 275, 319],
   [0, 20, 132, 204, 268, 318],
   [0, 27, 81, 178, 277, 317],
   [0, 19, 137, 161, 265, 316],
   [0, 21, 86, 244, 274, 315],
   [0, 25, 103, 185, 279, 314],
   [0, 17, 173, 207, 266, 313],
   [0, 13, 115, 195, 264, 312],
   [0, 26, 145, 157, 278, 311],
   [0, 1, 110, 163, 258, 310],
   [0, 15, 70, 242, 271, 308],
   [0, 6, 126, 239, 261, 307],
   [0, 4, 218, 232, 263, 306],
   [0, 2, 89, 205, 282, 305],
   [0, 16, 73, 225, 286, 304],
   [0, 5, 90, 217, 292, 300],
   [0, 10, 42, 234, 272, 283],
   [0, 7, 108, 171, 267, 276]]

theorem n19k5 : DTS 19 5 320 :=
  certify 19 5 320 rows_n19k5
    0x5050230c8411405f1b87d2309b27caa2e4c835ce636ccc2f4f520427114723e4542b8f40603618cea3e0e524009410d6010da1788b0c51304c4f421032a4e945c224486d1007c31d072e11632c9a278ad2f06214c8f200351c42605c440204e000a842c002dcb10003906d022ecc63b50a15cca2b000391061480c00000000c53ccde000c93b0f7198fc3a0121b00035421364fb2c0a200000210381ec003750906870000560002a1742502c7f300161203000065000031acaf444000011a00093001152649d0fc61464552286f12895000eb0d00020ca12900e2240000043000750ec070f8292fc0024820238001a0473e8b60001900000250ba23442218dc1e82c2f824074982711003477470491707e450e00e8020dd1b28c671d000000f2350cf3604d3d8113f8640bc823bc6037c0a3f4d138c28164a7214c2070b31442b460063b8001d80039c152ac33280a512c2d434871e0c33381e349011683c03d0c2d0011a47325905340582c8100b88816c46384c11301f0f4f01a8e2298cd1e49143900474ff43cb53c4c4000d325c00
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

#print axioms n19k5

def rows_n20k5 : List (List Nat) :=
  [[0, 28, 187, 195, 291, 337],
   [0, 24, 129, 217, 285, 336],
   [0, 34, 87, 235, 293, 335],
   [0, 17, 93, 109, 282, 334],
   [0, 30, 141, 226, 290, 333],
   [0, 26, 82, 253, 292, 332],
   [0, 23, 161, 174, 287, 331],
   [0, 15, 130, 213, 283, 330],
   [0, 19, 73, 249, 281, 329],
   [0, 21, 145, 205, 279, 328],
   [0, 22, 99, 224, 289, 327],
   [0, 6, 240, 245, 276, 326],
   [0, 11, 102, 186, 280, 325],
   [0, 25, 120, 191, 297, 324],
   [0, 10, 72, 257, 294, 323],
   [0, 1, 90, 244, 319, 322],
   [0, 18, 128, 255, 296, 316],
   [0, 7, 108, 165, 302, 311],
   [0, 12, 67, 164, 286, 300],
   [0, 2, 35, 214, 273, 277]]

theorem n20k5 : DTS 20 5 337 :=
  certify 20 5 337 rows_n20k5
    0x141408c321045017c6e1f48c26caa2e4c835ce63a8ae394e90d8f51c8bd36c1841081024632405427d081150309d13330f931cf441cd60884f01040269171791204cda1b4311f0b822cf8488a949916484cb494ad2f071278530d4620208005c440988f354843cc0013800378571ec2a364002a0e43a1290e4a72b1283dc00084ab468ed0007f3b0a21483f0ec99300dd000004640004800001201b124000560008306c29228cf42c9d09475000700004300d0a05848318a10e0fc008b73708e24c000000049cbf338822ec5d0e80015466000fb01cca409110000017000019061a01a000eb1d1151840c11c280010d224000000e0f800308604311c00092344000006b044f23e8652808d2551b000c5074001dc001bc0019c00108f60c101128d00540b290b64142c260004600d324c10bc342e8e339c19080b1118be1cc4d2cc86164ef270333b8941e8d4334760001c440e028c494acd83f8914a82b424514507e0903c078b4258871e00f30c6912c2d3f45a160a537cb047c1f48c852c83d384013484c3101016c97220ff1e4f10b8371a91d1910f2d4d34380a400a62bd2c3c11e38800
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

#print axioms n20k5

def rows_n21k5 : List (List Nat) :=
  [[0, 27, 104, 230, 299, 354],
   [0, 28, 129, 143, 303, 353],
   [0, 40, 152, 172, 311, 352],
   [0, 30, 106, 231, 304, 351],
   [0, 18, 90, 188, 297, 350],
   [0, 34, 205, 221, 310, 349],
   [0, 19, 113, 184, 292, 348],
   [0, 31, 118, 228, 309, 347],
   [0, 13, 78, 247, 295, 346],
   [0, 25, 82, 88, 302, 345],
   [0, 26, 111, 211, 307, 344],
   [0, 15, 79, 269, 298, 343],
   [0, 8, 256, 267, 288, 342],
   [0, 22, 102, 249, 308, 341],
   [0, 10, 127, 131, 294, 340],
   [0, 2, 95, 225, 287, 339],
   [0, 7, 123, 189, 296, 338],
   [0, 12, 70, 253, 313, 336],
   [0, 9, 154, 251, 300, 335],
   [0, 1, 68, 262, 306, 323],
   [0, 3, 151, 156, 293, 317]]

theorem n21k5 : DTS 21 5 354 :=
  certify 21 5 354 rows_n21k5
    0x5050230c8411405f1b87d2309b2a8b9320d7398f53a90444cbd204453e4db18cae0251706108489260d8903309f4c4721513540c270884f1b4c7269214943104c8b41d12010a9100f41f0d64c05e459343e0b8394cb3a4da2b480278bc1107123c5305c3518808098002a0842dd0b000b124d20490482ec00254b64a4ac408004440c318ba1ec000e4ed429154180033d28000001987f288000c0031d46c328003901b3a000138922c00020c003f094378002641d3800011cce1340001c000d02a000381c0a102d27000ec1d0af3cc3f148002745d424f74682c19400000000001a3ec211444320800375381846837c4a4e81c0a4000012f001104cc204b8003f932335194505704937000000ac004e4000000029025354eb044593500a0dc0e3c8003643b1dc6b360f6058ef1702426073124673f42f15802000c5054a021846460a338c6039cd10003e1608a1bcc02711c434891d8c929c7a01833308b30e842191010351f48cfa1f8ab238ee4ad0c341052346903cc312cf021c1e46c850f0e12d12a258ff0b41f16878294004744c348bf1a82e2c810004972213b438c43042816c3d4b055298191e5002f8d343cb53c4914d8dc4b4e247800
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

#print axioms n21k5

def rows_n22k5 : List (List Nat) :=
  [[0, 35, 195, 231, 322, 371],
   [0, 30, 151, 154, 315, 370],
   [0, 37, 102, 241, 330, 369],
   [0, 33, 93, 280, 323, 368],
   [0, 28, 147, 159, 316, 367],
   [0, 11, 116, 223, 308, 366],
   [0, 22, 114, 123, 311, 365],
   [0, 26, 138, 255, 312, 364],
   [0, 18, 95, 193, 313, 363],
   [0, 34, 163, 232, 318, 362],
   [0, 7, 122, 264, 305, 361],
   [0, 29, 194, 207, 320, 360],
   [0, 25, 103, 211, 317, 359],
   [0, 14, 75, 248, 310, 358],
   [0, 10, 83, 273, 304, 357],
   [0, 23, 87, 224, 324, 356],
   [0, 5, 104, 172, 307, 353],
   [0, 1, 71, 271, 350, 352],
   [0, 19, 252, 272, 319, 346],
   [0, 16, 82, 262, 325, 342],
   [0, 4, 76, 282, 303, 341],
   [0, 8, 152, 158, 314, 329]]

theorem n22k5 : DTS 22 5 371 :=
  certify 22 5 371 rows_n22k5
    0x141408c321045017c6e1f48c26caa2e4c835ce61509f3d5044210341cf936d13204cc18d224c418114724d4090d8bd3a8272b8225009045d26484e50c404510a94488b2e04004d3f1f06d178c74944f3d143268d64c0f83a5164d09e14ccb200da098bc2b435188440207105c8f33d2f42c3042933000000e4de35511409063b4840a8004e099365200012900000274c01b00045510198573f0c60d124000004a06808400288003b000338ca4508a00c381c0294dc75000e4138003744806c830001d000bf000522dc000004a2a136000253ec003a10924c8e19407008a71ec56000dc000670dcbb00000284003f927000ac51c0c1fc74334f35248611c003dcb12ac1a22546070060fd3e12548248122cd3d04542000c20f80000141164a00000e0a06b3ac003f400000ef10c952342c02cb0000161749805485108001cc4d2705c2c86f000d11dcbe154c1144f22d820184ee3d882290001e91a0bc60034000ac3b38c94160e03511f4352b430ba1f92e3151c3613240505244fa46523090e74a8d0324334e85a1d8a5078693847812c8703cd246cff0f0960e8c328cb40b53b07c0a004880b8f037c102983d4746a2d4003885b4e51843c794b11e528c42bc46130d31913c25d453c52d0650e40000
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

#print axioms n22k5

def rows_n23k5 : List (List Nat) :=
  [[0, 36, 121, 268, 335, 388],
   [0, 44, 114, 244, 342, 387],
   [0, 33, 169, 259, 330, 386],
   [0, 25, 134, 274, 337, 385],
   [0, 27, 162, 172, 329, 384],
   [0, 19, 87, 252, 326, 383],
   [0, 35, 164, 188, 339, 382],
   [0, 31, 125, 204, 332, 381],
   [0, 13, 102, 288, 322, 380],
   [0, 30, 103, 257, 333, 379],
   [0, 38, 113, 197, 338, 378],
   [0, 9, 119, 295, 317, 377],
   [0, 28, 105, 238, 334, 376],
   [0, 20, 106, 284, 325, 375],
   [0, 12, 112, 291, 323, 374],
   [0, 4, 101, 293, 314, 373],
   [0, 7, 170, 294, 320, 372],
   [0, 8, 123, 255, 324, 371],
   [0, 16, 88, 277, 331, 370],
   [0, 5, 160, 171, 351, 366],
   [0, 18, 99, 241, 336, 359],
   [0, 2, 184, 292, 321, 358],
   [0, 1, 62, 65, 328, 345]]

theorem n23k5 : DTS 23 5 388 :=
  certify 23 5 388 rows_n23k5
    0x5050230c8411405f1b87d2309b2a8b9320d7398f5411133a8ae205223e454420db498364c540115443311709c0948472240bd18d2553d53060134d49f1789a0c530010b822c6d448221014e5484f31d033587c4fcf450d342a507458e53e035368e9200ad14cbc32c6223c441c49e02017098572a0f33913e355423a07b3dcac000c65591a0015836484444931fc3006ced3000033c0303155288ca55cde45538084b122875408000004e0e4000d10b4180000012464004bc00158b74dc000000014807000922fc1a23825284004cc4800083338660a8000000b3b04a374bb000001d1290006c0e0fc42816000b0264004ac68000eb4a0004605d000820013d001412912a370cd1dcaf195471c03f480f20800011d241545c3d83e0a51f274001240048c911840019cfb000000280010c000753628c37000c2518241082f2f90916419180760b0001acfa404950080e29d3a0010d41411260d40ecab0cd45000c52d8002247a38cd84b81c39cc14e46f47086344281f910134c9018a0380b34c8ef1ccfe2e89427058235140ac154305103549535510e94c540b43c0871682d12d1b03cff384d21e03c43896078101a4c3340a5474975280116c8507cdf1a888520b50f4fd0b8644ecb23b8c41312d5650f4b0001e4d349c46299003c400478e25513c52c00
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

#print axioms n23k5

def rows_n24k5 : List (List Nat) :=
  [[0, 32, 103, 122, 343, 404],
   [0, 43, 147, 253, 352, 403],
   [0, 28, 208, 217, 342, 402],
   [0, 36, 200, 269, 348, 401],
   [0, 29, 95, 273, 345, 400],
   [0, 33, 108, 264, 350, 399],
   [0, 30, 207, 211, 340, 398],
   [0, 20, 182, 204, 335, 397],
   [0, 38, 155, 161, 351, 396],
   [0, 31, 136, 279, 349, 395],
   [0, 25, 118, 255, 344, 394],
   [0, 14, 94, 263, 339, 393],
   [0, 11, 292, 307, 333, 392],
   [0, 34, 126, 271, 354, 391],
   [0, 23, 88, 262, 346, 390],
   [0, 13, 114, 216, 337, 389],
   [0, 10, 152, 234, 331, 388],
   [0, 17, 81, 300, 347, 387],
   [0, 1, 112, 288, 384, 386],
   [0, 7, 225, 267, 334, 382],
   [0, 18, 91, 303, 359, 380],
   [0, 12, 198, 214, 338, 373],
   [0, 8, 166, 171, 336, 363],
   [0, 3, 110, 293, 332, 356]]

theorem n24k5 : DTS 24 5 404 :=
  certify 24 5 404 rows_n24k5
    0x5050230c8411405f1b87d2309b2a8b9320d7398f54111345d12459222f5312b8f91c8ea49827500091150827c6336c540d89053d35510184c0813315e54cc7588131f04f22c3140cd61009a010224d05e2a53f3954e1b5212e15d3d10758552495432b4e9368bc3e0cb2788f14c441c426200350206205c002dd0b120004bcde031022c400000bb00000570b615d604e111454004cc004180e2e80022800000a23b51a0fd19318000c1374810a33c4e2a0d50012424cdd0001b2640004800000472b08e001652c043000562100b36400328fc218f30d0001489d000ce000a147cf73b1640340042523084e41d53e249361741600020170000686c3a1420e42f0013d558830002a1dd5819885094001a1410b07058c6b184243ec461811851cdc3bc00535552bc000014c55c335446f1ec00525504a4551e8fe1d0f20001d000380440033400244f6001462900028089164291943b1d8b319ce0128c50ad481fc033b8d1000981f8954ace3001104515b4a04d57c1923415008eb39cc00711c3f51b0f8a7270c94b80728cd443458308df340fa404ab0e8004e8b2144004c849018940dc004a8423610559c7803c2d30c693fd3912cb40f0f0078a51692c4309621ce1041272fd0e598793482e528c4130012205b0f41f564c125d6834c734ec6a0292d401452f8a63893c2d4f10a14b47882550645691d43c00
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

#print axioms n24k5

def rows_n25k5 : List (List Nat) :=
  [[0, 46, 155, 295, 371, 421],
   [0, 38, 189, 257, 361, 420],
   [0, 31, 199, 228, 359, 419],
   [0, 41, 237, 253, 365, 418],
   [0, 32, 161, 276, 363, 417],
   [0, 23, 136, 282, 353, 416],
   [0, 36, 180, 206, 358, 415],
   [0, 40, 117, 264, 372, 414],
   [0, 27, 132, 274, 364, 413],
   [0, 28, 100, 311, 354, 412],
   [0, 22, 159, 225, 349, 411],
   [0, 19, 116, 261, 355, 410],
   [0, 33, 121, 227, 362, 409],
   [0, 21, 200, 213, 356, 408],
   [0, 34, 123, 285, 368, 407],
   [0, 12, 107, 321, 345, 406],
   [0, 15, 99, 169, 357, 405],
   [0, 9, 102, 279, 348, 404],
   [0, 2, 307, 317, 352, 403],
   [0, 4, 82, 269, 396, 402],
   [0, 1, 81, 92, 370, 400],
   [0, 14, 79, 277, 380, 397],
   [0, 3, 114, 271, 344, 381],
   [0, 7, 74, 303, 347, 367],
   [0, 5, 158, 176, 343, 351]]

theorem n25k5 : DTS 25 5 421 :=
  certify 25 5 421 rows_n25k5
    0x141408c321045017c6e1f48c26caa2e4c835ce63d50444d2245d314d52650121420ea151252b8f927c2733081114905101853d3f18d530d8bd0247236c6d011304d0d6579430c47c100b804d620885e3d0c72a48b13d125b51626903575713954e5b0f85496141d70200ad32cda3a471110532f0262788f0203505c62391294e147444004552800093228003a13a440fc450005710b518003b4001d56000cb159400000004dcc000000354de2384e21057409394f83f0007b5900053506481515580c4906c508002a000148fb048481d0920c0a23640001c001fd0a37443000ac2fc002c0ec0bcfe198000008306d5558c212dc0026470000000002a058001580b000eb31834244001a0cf0005d0000027447000c50814509433344bb5d0ca0b0a1044fd49ca45cc00000c20e45c324654256b5d8000001a5bc613cc245d4000ec00074dc0f8292616a550ce008f75b867054772cc001cc552bc60340821280a218002704d304594ac7a0ac00108384a80e434a3350e02d949000001aca71194c1443a541580187638cbe1f81c52101254893c8002ad1a39cb24152f4cc85360ba1251c3bcf637d1f4b9324f5231bc0d0015b55c8d160fa4301957ca050567168a53c02d078961a50e2d04b0f0d24740f21cff30c0146566250780b86a384105645b46cd32d43d07d3b0a0881e464000ee130973116829972528373c53c334e24d918401775692c5a51e52d0f4b400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

#print axioms n25k5

def rows_n16k6 : List (List Nat) :=
  [[0, 22, 64, 201, 213, 365, 406],
   [0, 19, 77, 91, 310, 366, 405],
   [0, 24, 85, 196, 335, 370, 404],
   [0, 15, 148, 232, 338, 359, 403],
   [0, 11, 125, 176, 259, 356, 402],
   [0, 6, 104, 109, 235, 358, 401],
   [0, 7, 82, 163, 281, 355, 400],
   [0, 18, 105, 185, 305, 367, 399],
   [0, 23, 112, 178, 241, 373, 398],
   [0, 20, 173, 209, 324, 371, 397],
   [0, 4, 117, 210, 300, 368, 396],
   [0, 9, 57, 88, 341, 378, 394],
   [0, 3, 144, 260, 268, 360, 390],
   [0, 10, 59, 145, 339, 372, 389],
   [0, 1, 71, 147, 316, 354, 383],
   [0, 2, 54, 161, 336, 363, 376]]

theorem n16k6 : DTS 16 6 406 :=
  certify 16 6 406 rows_n16k6
    0x606c301145a1bc84264ae30cd81d0ed224dd17d0245c4a41c203c80b4b13127835470ec321412cd462b5163082f3c4d72601a014dc5011b515011106e4185920d2b4c07331cb22748807c34178490280f3ac00454433d93f0b944000f0001204682400000000c11214a3d4000e48d0012a4bc2747d350cc1952400000f925cc600000038d6000001e0db000a20007b078f808c00270b70e0f44d1482091e3840018c00098872300000000001000000041400000a12d8ff1600041000138773dc00380371e85d0010b4cd23000002b00000000241381b40008842188001c80048866000cc00000000ba094b111d0a534a501000134d53003c4dcda048000014c00ca022ccb0002d2e5210508f0244c314cf000e42580037ca400065020ab0005752c3b2fc32144004d80026c7d17011204ce4f80050ce32f0862c0003101332800034414a52e450fe1a00040c000e8000300046461118bb1d90e2d40014079159091f110000a32488e351083345b364aa0d8001b00051c4f2546b1c4000010d0007019ce60a4a73790f060e22bcea2691d0b04b190802289f3bc0005d32214913441d4a12d0f8e54e8b414c022e0a60c40044c1c3a4280013d3ed4218125460ee3406924c541f8070554f0a9393e8c90f43f490a83cd114ece7538d22f42b2a401148be05894498fc1002154010155123a10c1fc6a1d4d33f53c49c00
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

#print axioms n16k6

def rows_n17k6 : List (List Nat) :=
  [[0, 24, 107, 228, 255, 389, 431],
   [0, 32, 149, 239, 342, 396, 430],
   [0, 16, 110, 323, 330, 382, 429],
   [0, 17, 125, 229, 302, 384, 428],
   [0, 13, 129, 200, 318, 381, 427],
   [0, 18, 93, 165, 329, 387, 426],
   [0, 23, 137, 201, 306, 395, 425],
   [0, 8, 171, 257, 357, 379, 424],
   [0, 20, 144, 156, 295, 390, 423],
   [0, 1, 62, 216, 346, 374, 422],
   [0, 10, 111, 142, 254, 385, 420],
   [0, 2, 115, 338, 363, 378, 419],
   [0, 6, 84, 180, 350, 399, 418],
   [0, 11, 98, 183, 358, 394, 415],
   [0, 3, 53, 221, 354, 380, 409],
   [0, 5, 43, 195, 340, 391, 405],
   [0, 4, 70, 150, 332, 392, 401]]

theorem n17k6 : DTS 17 6 431 :=
  certify 17 6 431 rows_n17k6
    0x181b0c0451686f210992b8c3320d83b5023c89e45c5f0d507128dd4b07402d315051c2cc89559464042056c1a20d1641955500ad0155a1b94535c4446c2f1652b260ec4c0f1370c231c88274b21cc5e124340281f3ad4a3c0cc0011525d350012a000004bd0027149468c131905000190013f000ea000ef5110b1e15457c2e1b5594d0000000f0b55e000000e4584800042833000cb1c81e384000c882174f6138434cc00000635211f2b07700000000000008d00000120ca21c0e090002dce4000002c4e00003800000000002e909000003d55d1ed1e1348c25800010d6288625880026cf408cb6000db38d61000000610e00076000b900123024001080319800000903cc7a4a4374352e000c0314000d8474894d000a1074cf000080480020457144000014c4f88f0880009d4318538170a00000045160194ff000861301448504001192550c22d32294e61b07926800044004dcce098ab140c9001472d55305c0d1c55852caa37cd5000002e000200b0000134d8da394cd158bc00053104af000a403000248640705b3a4853b8e23502c1a0460083c2384b09400364a30f9131f5082ec311ac0000021244294609f474fe01c523e55c00103000d11c00013c75181525911029d5753c8a19cbf311630ec7c494fb4e8284a03d5392d43cd20fc692a0544f4153f0f81f9420012439c2a2f416378934ecd0041393dc011fca6498a94446a1002b3e950154b4448d3594940e8fd4f15149ce82f800
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

#print axioms n17k6

def rows_n18k6 : List (List Nat) :=
  [[0, 27, 73, 135, 379, 412, 456],
   [0, 34, 136, 193, 300, 420, 455],
   [0, 19, 175, 243, 254, 406, 454],
   [0, 22, 98, 195, 381, 411, 453],
   [0, 28, 86, 87, 278, 416, 452],
   [0, 17, 160, 255, 337, 408, 451],
   [0, 10, 106, 217, 311, 400, 450],
   [0, 24, 75, 245, 348, 417, 449],
   [0, 15, 99, 225, 318, 409, 448],
   [0, 2, 63, 253, 380, 398, 447],
   [0, 7, 112, 259, 368, 399, 446],
   [0, 12, 122, 241, 307, 407, 444],
   [0, 6, 70, 246, 362, 403, 443],
   [0, 4, 133, 154, 275, 426, 442],
   [0, 5, 90, 270, 358, 418, 441],
   [0, 3, 118, 350, 375, 404, 430],
   [0, 9, 74, 215, 376, 414, 428],
   [0, 8, 53, 222, 242, 410, 423]]

theorem n18k6 : DTS 18 6 456 :=
  certify 18 6 456 rows_n18k6
    0x606c301145a1bc84264ae30cd8320ed409174b0893751c41d310d4742ccf21294102d56519162785f5ad1b0801a56d2b260595c1554c0051116a2b46e3b02f569404056f5148335cc2418c73c4b2274dc1cc881245e0d01f028cc03c0010cc1010c6001544fca242d4400174000d656463198000010036c001212a5cd051395f4bc094d53e2dc9750c000008d000a10015e038001b40032ce1428000006219534000000009c000f604872090ac32800000001354a208b6480003ac0d000002c55d21c1900000000003c08c47d091e00000123381493d42313000000000e45804400454002812246929001330001e4b800000270000035451520df1b02e300da3145d00077000ff258100b5693a90400071000000cd6e241470e0003bc00098002ac322e96826c002d4002045054d6d588000f0b0000002195822ca53e4005dc3e584004387b108cf06061190c95c9763904f3d0b923c005e532000001d9080b06811ca44e09f5c578494f8000220ec005806b07400434310a5141e83d491190013737800338001c11e570e3248673ec1700c0044c00000bc46000334b400000000e9484283cd3d0010c5087d000d4228ee38808094803640028c1c29cfa2a84112c851d48e2e0002ed282453615c564b4af4e8794414d0dce60504625552008531f0fe29836344f755d032fc0c311391705b0840053d4c59d64268933483f39c075b0151f85443d112f5633f0690a81604ca839452538550055052c944ec40475750acd01a9262a5655e8e80e87f5456634cfd49d124f0be18000
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

#print axioms n18k6

def rows_n19k6 : List (List Nat) :=
  [[0, 36, 78, 210, 385, 443, 482],
   [0, 28, 87, 206, 406, 437, 481],
   [0, 20, 151, 276, 332, 430, 480],
   [0, 27, 95, 290, 369, 439, 479],
   [0, 19, 218, 395, 398, 427, 478],
   [0, 21, 121, 245, 347, 436, 477],
   [0, 25, 133, 207, 306, 441, 476],
   [0, 17, 161, 225, 313, 428, 475],
   [0, 13, 141, 388, 402, 426, 474],
   [0, 26, 81, 172, 283, 440, 473],
   [0, 1, 184, 253, 371, 420, 472],
   [0, 15, 153, 273, 366, 433, 470],
   [0, 6, 129, 284, 393, 423, 469],
   [0, 4, 227, 239, 403, 425, 468],
   [0, 2, 62, 147, 362, 444, 467],
   [0, 16, 156, 298, 352, 448, 466],
   [0, 5, 71, 163, 401, 454, 462],
   [0, 10, 73, 179, 400, 434, 445],
   [0, 7, 84, 201, 335, 429, 438]]

theorem n19k6 : DTS 19 6 482 :=
  certify 19 6 482 rows_n19k6
    0x606c301145a1bc84264ae30cd8374ed409174b1414c51c41d562cc3517c9e56c743c9550804a22546569403200b5ad2b0153020cc2111800686e5c16a3b1456142f5fc98164ad4596f4058446cd7370f1418881ccc72c8492743407c5e028194d40f454ac55169468580015915c24400cc57d6e2c4ab414000104e57934000001741e0005c2c00000174358db10c00000eb038000012a5cd2f32c0000078001890013f3c023024001b4006204d234480010b00000001445f8002dc2e0015d0e5835c872000000000000138088003d8001dca225c330014a0008c03482000000000033d335893e4dc9c0010a0014958442000e1000002d8ff3054321cf50e1040002d09c4c3a81200000240ce285770010911c002d463000ef318325d800354da61ca5000002d0001b000000004800045160630e04648f0447b0980048d8b44c7625871460005d40039056000004d8003d000000031889b204180003c290ca5f42516d1f3e54812d82000001e8d11440037d22438d4364860dc615a01d1811e0400822cc0000925b54d38c000012154ca7254f8001583413d4203b3a4a00b14c1403e4a4c54b89a001472a942434ee000002458a2000c0c47d3f8af000000d87540c001acf3084e2618002994f000003345343085001714e8fb63879398702383d0514e1058d3dd5c324001f0a305cba4c97c199392fc6813c02605100a48a59cbc54852378463e9574949f5b1285912d070130003a3114b58ce71a43f394bd2a1115e42a498071f854054b93f00124d78348650a10f19c16100be1fcbb4ed241a82b155502513c3a0b82a51d5e96663d655ecfd545121912734c00
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

#print axioms n19k6

def rows_n20k6 : List (List Nat) :=
  [[0, 22, 180, 285, 386, 457, 507],
   [0, 29, 84, 261, 351, 459, 506],
   [0, 35, 169, 282, 405, 463, 505],
   [0, 26, 231, 254, 357, 464, 504],
   [0, 31, 124, 295, 309, 462, 503],
   [0, 21, 118, 358, 423, 453, 502],
   [0, 17, 104, 412, 420, 456, 501],
   [0, 32, 157, 219, 350, 461, 500],
   [0, 12, 230, 284, 426, 446, 499],
   [0, 19, 139, 274, 388, 452, 498],
   [0, 24, 112, 173, 368, 460, 497],
   [0, 5, 83, 253, 271, 445, 496],
   [0, 6, 80, 244, 427, 443, 495],
   [0, 25, 184, 191, 398, 467, 494],
   [0, 11, 77, 176, 339, 455, 493],
   [0, 2, 143, 203, 355, 449, 492],
   [0, 13, 128, 213, 332, 454, 488],
   [0, 10, 146, 221, 307, 458, 486],
   [0, 3, 109, 407, 411, 474, 483],
   [0, 1, 57, 291, 418, 451, 466]]

theorem n20k6 : DTS 20 6 507 :=
  certify 20 6 507 rows_n20k6
    0x181b0c0451686f210992b8c3360ed409174b1413c94641d562cd6b02c89601311d1853204a0817056d7f3745f610354709e45995668440bc59260d70696a014834ad551b8c2651995016f514ad3b1304051b568f122049418dc028b231c731781f27434400ac000001b42441482001936613542cb13d8815f800679835f4000b98221c720000000115234002199d0000000000000c10000438478000000000018d340000008d894680000033318d60000062009428f56715f3306c10c004fc005108c06497528e042400000db28800001744a8621c4391dc0000154120000012f03d5e000e40001e000005649c4e08b0000032d73001201608a5a5491d8a148d8700000001865b80015c3800000649975340038c0000cab47c2d294004dc5d03922588c0138b03ac002dc00088f05dc5c021330600000000000df314423a80043851328ef0c94c09cff3e4a458475001045d8370019b1341d104aa00047000003eccf0f0125a000258af000b62e91e54d485b450000664840d1195d4f80050d5843426000b538868280f845000000f426c0018513430000ec025e4ce08529684fa35411180f30b000195194b9084d8b95c9a046007255640a53a19d4b5e0a73680014d670007b4f4b8508002fc0053d6c324310000028c003995267c4c268560e963050c45806b0013955ccd0d8d4298d15f028149810308013c000403e4c8001c1251e94e16ce500025240d921575570173a400248fe1f4ee4a18c5c5032f18e04c004911062d2d1e4d06349f379470003d64596070b42f5113f0151f9a30a8d224c8f5403f1a4542a13b39c910ad65688941547c0597a49840448d312c011a8bb2f8f71fd0f69064544a949d6663c8e474fd3a18a5ed3c64000
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

#print axioms n20k6

def rows_n16k7 : List (List Nat) :=
  [[0, 22, 158, 319, 506, 514, 541, 582],
   [0, 19, 140, 268, 397, 478, 542, 581],
   [0, 24, 138, 236, 332, 498, 546, 580],
   [0, 15, 102, 193, 315, 426, 535, 579],
   [0, 11, 89, 226, 405, 499, 532, 578],
   [0, 6, 157, 349, 391, 503, 534, 577],
   [0, 7, 141, 196, 289, 379, 531, 576],
   [0, 18, 113, 239, 371, 468, 543, 575],
   [0, 23, 198, 290, 407, 490, 549, 574],
   [0, 20, 60, 271, 448, 511, 547, 573],
   [0, 4, 108, 180, 354, 425, 544, 572],
   [0, 9, 115, 225, 504, 516, 554, 570],
   [0, 3, 61, 149, 280, 515, 536, 566],
   [0, 10, 47, 191, 341, 496, 548, 565],
   [0, 1, 86, 163, 327, 400, 530, 559],
   [0, 2, 67, 120, 322, 482, 539, 552]]

theorem n16k7 : DTS 16 7 582 :=
  certify 16 7 582 rows_n16k7
    0x708c3f16c7724caf32ce740d1f2653b2d5251f5575cc61574295040d63d95344455e53a425ab3b5b1399724083e5011e32822019246a9786c15616892570762b98e65098420ec340b40a0441f0600317e00139554054395b40400000004fc0458938244005f4001d43d25d714f8000000b41ce52087b435776d80a001a9001af000211980058443669b500000000c93ac000012a000d60000009c00000005196000000430cf5f10000000001992044a0b80051400001292e800195ba000d50010600059474120000048c9e6e400598006d0000000017c8000049390001d0000002d5118d64c000819e0007a0012e240b950d0b5946a258ea04400000be2b426274f200182000b33200000000675640012d001b80004800000604103511c338863c52223c0f0009c5284e254695c0000002c000da2f4000003c5d800524006319200064001a8001ae00c004a07f161980c8000004d0004200085600d9001120005e00000024000017b000f0520e32b00030569000f6000b20015451c005691100031210003fc000001f3a4000006d0584c000003d4d30ad686cc00000004140009451001274b000000c065d1031cb86703b59c9b1a1a1001bd360a2000734dd85000153346c57d316f13d1e45018c41428303bc0061000000dd681b7000f4000e230cab0504715c9a5bd302c40004ca5284352f0005d51b20c5d43d213a12b224dc00000000003e44f0019b62d91039bb68c022380060ca01bcc22517f54cb74cd590d17a290f82a81e0003a1f808000b0000d758da20bc2a220d24540000067091a74c9ad3cc004d840318a31ad421b91a37d3c001200dc56000004504636c4b330872ecee188bf1c95e1718a640fb3dc530cc0022c7865819378a767d264bdbf61c1b6994d6b03644d17548fe3e9586f8002d94f6c9865ad4c000525b88c310702a09f071040e14e5d11606054228e02996c69134069183f039384015a8fd074c562150154007014b1c56d4d4172a48d00119545a562400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

#print axioms n16k7

def rows_n17k7 : List (List Nat) :=
  [[0, 16, 110, 239, 407, 408, 572, 619],
   [0, 25, 113, 136, 363, 475, 582, 618],
   [0, 26, 80, 118, 426, 550, 578, 617],
   [0, 15, 106, 172, 546, 551, 570, 616],
   [0, 30, 188, 233, 293, 435, 583, 615],
   [0, 27, 204, 265, 396, 518, 581, 614],
   [0, 14, 97, 190, 317, 416, 576, 613],
   [0, 17, 134, 335, 388, 438, 577, 612],
   [0, 21, 69, 305, 424, 433, 580, 611],
   [0, 8, 153, 334, 393, 495, 566, 610],
   [0, 12, 68, 264, 368, 534, 575, 609],
   [0, 3, 79, 225, 454, 526, 568, 608],
   [0, 7, 64, 351, 437, 545, 596, 607],
   [0, 20, 78, 121, 327, 468, 584, 606],
   [0, 6, 55, 292, 321, 520, 594, 604],
   [0, 13, 90, 163, 261, 361, 574, 592],
   [0, 2, 151, 274, 436, 488, 569, 573]]

theorem n17k7 : DTS 17 7 619 :=
  certify 17 7 619 rows_n17k7
    0x1c230fc5b1dc932bccb39d0347d3b55d735058f035091855d2d595495563458e0a5ab114ed57194265791f5721d822248e66c43e328ae479aa71c067345a7193a7310250178490b46c0d03b1080a00c180981f0441643d668000005855400588f24a8006655b1285f0011d00161178005197e00139000434fd230018d00091000ba00193000003c466048004a57d0b800001b6000001384900000404000000025c00515c541dcb609b500032580002e4d6000000840000000000480b5710012866065604110004d000004380000138000004f82700177510311906a3540000063000c9551c41d5ca3944c0015a6e8002083c000e42f9d233c00001d1000ad00000434eb6e49e00005010001ec003a8b3000420006900090204004000b0297c000c8000bd4180052886000161a0002740050c6757c00338002591c00000000f00802c6a40000000001223bc000000054c85289af600474b9595250c000000c0267400031cff054006f400000005c1050000000089630002e0cd2b0a16489c6f19e4b4000004b5d8f638cd42c99d521277581003cc1754001d18b00088000005799173ce9684000000061400369123d5c3681c96d12c000000019723d1b1e8006a00030000611660d4d3281210002b5edae2000059400000d94c50b00c95658ee000001cd116fc0051d9c0bcbc4dcdd0253d000b70d0a545400001d46f81906c00000004c17f0008e1e4843480067db830d26001640009b144ab370723e40029000000004288b000fb250b1000df450576cd69050130012f0601a69dd3440c25a078174f80014d3f850709ad7208a3e942410000dc8760c00379877641f000c67600027c00038f42ec000004f738a35bc003cc3b3318645d4c0783309402001670d8561fd2b361135d5bb2fdb72a8a7000082d841171a6000240016376da32c14f7683a4d96e6b13c4cda26c94b4586d3891a14c621bd522996b2688343d74561206284035dd75a8db640e8070701f9185e94e4c9501504631038381342a08c3f07166c52234390746c0a9883856d1b9c031401154a9695195b1a43dcfd545891addc4d5c105c00
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

#print axioms n17k7

def rows_n18k7 : List (List Nat) :=
  [[0, 28, 171, 322, 329, 485, 612, 655],
   [0, 29, 87, 140, 338, 551, 620, 654],
   [0, 14, 82, 176, 540, 579, 603, 653],
   [0, 30, 220, 260, 479, 538, 616, 652],
   [0, 25, 85, 249, 388, 518, 610, 651],
   [0, 17, 97, 161, 463, 573, 604, 650],
   [0, 12, 240, 395, 406, 428, 605, 649],
   [0, 18, 107, 264, 398, 530, 606, 648],
   [0, 9, 75, 191, 424, 543, 599, 647],
   [0, 15, 195, 347, 374, 574, 609, 646],
   [0, 4, 125, 245, 341, 393, 596, 645],
   [0, 23, 61, 149, 334, 527, 618, 644],
   [0, 1, 106, 160, 207, 578, 598, 643],
   [0, 8, 186, 265, 439, 509, 608, 640],
   [0, 2, 100, 183, 421, 550, 617, 636],
   [0, 6, 90, 218, 410, 564, 619, 635],
   [0, 5, 147, 300, 381, 505, 607, 628],
   [0, 10, 239, 242, 407, 516, 611, 624]]

theorem n18k7 : DTS 18 7 655 :=
  certify 18 7 655 rows_n18k7
    0x1c230fc5b1dc932bccb39d0347d3b55d5d49573114ed2d58f6ad9526579424d16c5c70347d0a5e373461504226a93a6385a651e96c0067887640972718ca2b8920f9cc7a178399565711e501082d1240a0ec110d0260601f00c51800000000f55556c0000101244f212800000000b88210da9000000000041daf5149700000278000858d00193000006d800394003583c000595899a000eb0b400000c96d4004e442204f1000271252a00075665e100032000cf000005c45f275e77153f000005ddcb3540012000528001ed61000002880000000014125980074831160001389c001b4001604a400524f0001440002c24000001d10004702cf60017e678004399817800000960000028400044005c165001690019d200665d800000ad13400000e43517d63000649646e8b33a90d000a00c1a82e8f5780ac001ae130866e52e000c8798652acb24746a5a00048c74000007b8da2c5f2710ce43148001ca60900001ed59c007c4006709b2e44b1e80021400419d00006900000000f44b4003bc003fdb800000604d9470000002048800001380590500000011d600019000005f00365db3000640003500010000004f94d0980075400001311fc9f029c34480000000724090000034c1500000000000014c0603400000000687b000001f050d150000021128000d85bcc7225110005718c005d4004c0be5ed330acdd1cc00764cd46d80305df484aa7799b00000451cf3cde50005d790b0441d86f4793e48830c5619da77d527684000cdad000bd6f0dc5515a751f44c800615133002f001a03f80052db738c5c000b82956e51c0062ce96450442d743083b3e17f1b4000081b611eb000b77bc7e0504123d535640f348172d9bb7390a038004dd2c7080000095021c82901f20c001b000000d722cdb61c8767db20693d469d776c00481263dcdf53cee0006f14400094a37cdf731952560fb0ddda57d8a619902392b7d8460008a539a633142079a31c9ac6583a74c945e86e29cde38853001176fd830d840688e85ac9a140004d8781ac24000fa6f95e0a92f000544d0fc58ca85b0c4070e02306213d3c46070458382f188298550740143d501c4524d4bf7716a690c5235c03f4397e0a92eddd3856d04da5705197a98954400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

#print axioms n18k7

def rows_n19k7 : List (List Nat) :=
  [[0, 36, 143, 257, 589, 611, 653, 692],
   [0, 28, 174, 188, 301, 479, 647, 691],
   [0, 20, 156, 262, 348, 521, 640, 690],
   [0, 27, 184, 351, 541, 579, 649, 689],
   [0, 19, 87, 232, 263, 613, 637, 688],
   [0, 21, 123, 217, 403, 502, 646, 687],
   [0, 25, 177, 295, 492, 547, 651, 686],
   [0, 17, 83, 95, 377, 608, 638, 685],
   [0, 13, 164, 218, 371, 551, 636, 684],
   [0, 26, 135, 275, 447, 585, 650, 683],
   [0, 1, 126, 246, 455, 571, 630, 682],
   [0, 15, 115, 204, 321, 531, 643, 680],
   [0, 6, 67, 199, 296, 599, 633, 679],
   [0, 4, 141, 271, 452, 573, 635, 678],
   [0, 2, 71, 74, 440, 598, 654, 677],
   [0, 16, 147, 239, 402, 600, 658, 676],
   [0, 5, 96, 385, 414, 615, 664, 672],
   [0, 10, 63, 372, 404, 554, 644, 655],
   [0, 7, 162, 222, 304, 469, 639, 648]]

theorem n19k7 : DTS 19 7 692 :=
  certify 19 7 692 rows_n19k7
    0x708c3f16c7724caf32ce740d1f4953b55d7363dab65579575c73b4451f4d173499505c60a4612d5b1731aa4240d78d8e019942b902169ff088927a5e24e9b08143e7f8ca1d8e65c9e855a045e11e49140570b4261083b060340440a07c03000714001d562015cb000c90019a00000678d6209a95558d001930007b56dee33cda0100000000405af664007b59d16400001d202c005c400475235ddd1001615189e000000000041c000012a355e10285f394810490e2b400001e73640016000000eb5f8000004a001604e4006d945660803519c274b30f4f2740000b93f4345e360006d4112e80000000199290c89110c0000000000000017d000ac7b000000000020a000490000025d66084008254a000b90b4f1000a27f4102c8f61940000203000000c40000086471226d17009d0c001764000f4a000000000018c525926e92e059650017c000002844e0020e2240000000418006e4f583544001c400000000007291260800215e0241a8001640000000015191e6000002f835000003c1ae70d2d5a496211c92704d3200044488001df390b865c000019b12181001e56e0ce534ea18cbd000140000015c870003c0003400211000517ac000006a5a000840003d0130000049c42520004b05d0014c4e000001cf000002dc003e50b5ed107a8dd8213e0b1fc59d800800000069809542acd3000500c15a7380075800280a57c8d70009b75400000003fdbd099f15bcb1000005d4003e0001d03b37000131d900dbc6cc00000bc7d5d8414008311b4847a29041001f469c0068515000000007336dd457c684c585000006b5fb02400000e323c00805a01e4370014b4ac003bd433a5374500075c0054dbb2ec95000c156447000674f41f0009f29c56611f05fcf784c332a87f4c01e13d0f0021214c361880083ce26ddfa000253019f1703a800003ccb03a1f353c6d698241f8a600a075b90a30d135d0403f8003ed5e6b17a000000ad1a480002380060d26148b651d2f4d80e0bd4e4cc6f4106c0204661cc2064947dd3c28d1758dc231c9a001b2721f6508001c84b3e80031a0b06d6b68ccd37dbf22d8b001916286e64078548cc4581877986562064c9be76da22fcee7913423054768fc3816c000386201a2a0700706b540013116a461ef20cde74c1d154fd2a48a69017234391c5c0315a54d42a384d27e1dd851dc7e5517056d6598946400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

#print axioms n19k7

def rows_n20k7 : List (List Nat) :=
  [[0, 27, 157, 268, 347, 409, 676, 728],
   [0, 25, 90, 262, 335, 540, 678, 727],
   [0, 32, 166, 374, 606, 648, 683, 726],
   [0, 21, 115, 212, 321, 525, 671, 725],
   [0, 28, 151, 263, 624, 640, 685, 724],
   [0, 23, 176, 256, 360, 514, 677, 723],
   [0, 24, 143, 323, 439, 561, 682, 722],
   [0, 14, 83, 228, 390, 611, 670, 721],
   [0, 12, 99, 326, 484, 619, 667, 720],
   [0, 20, 126, 270, 395, 555, 672, 719],
   [0, 13, 76, 169, 445, 633, 674, 718],
   [0, 22, 140, 248, 468, 581, 684, 717],
   [0, 7, 178, 186, 371, 518, 666, 716],
   [0, 26, 194, 199, 497, 629, 686, 715],
   [0, 1, 71, 358, 426, 623, 712, 714],
   [0, 17, 75, 224, 405, 644, 680, 710],
   [0, 3, 67, 98, 529, 634, 668, 706],
   [0, 6, 88, 202, 372, 595, 687, 697],
   [0, 4, 128, 481, 618, 636, 673, 692],
   [0, 11, 142, 384, 444, 594, 675, 690]]

theorem n20k7 : DTS 20 7 728 :=
  certify 20 7 728 rows_n20k7
    0x708c3f16c7724caf32ce740d1f4ed575cd8f6558e651ab574ed345c7494617342903499424b578c7d504456c5ff7a61b5e605789721d93a0f8ae7a1aa88422248068691e7f902168ca811c639956732206c14049178570b41f0d03b0980a108110600303d00000001a96692a66475748d60b9fd6d9c54760372c005c4006bc0000074635933c923395fc00043002020007b324667b9d63ac3c6d4005dc00744007b52933c7a78619438000000079c2d354000000087c004e4002e800518000004220800049d56d0f1740000020a000002b44a4fc004a0654040000198000004ba262790d8254500000000212e5622cdd441c818940000166710d4001ca16400000005f8f0045551258209c911a80056c00002087b0004b45f0000027400000005c0007c8003697d25e0720161605ba7c4e4000487ed650000080400000001fcea5d80052938288000c92c001cf218161a400001b900000002240002c448000013e47218000d9510472b000001495f0008792274d80430000018c6480000085285b8000b8000312c800000000006401415000006a06d00111000002f80000000400f67c035000c8001ae000003be173600b0640000000210ce4183b875e05500049c00001e60015a2940020c902f58b6459e65d9d8184e0006c00000010005a4000d0413d5600009c258000800052164375b306143000e37d5152ac001600a06c00290007d0e91a000000261340034e2a6f4005ee230005e2c57f000b75a0003d0008a400001a1659a0441eb30400000dc000304512b6f04c4c400000ff42c0306800670001cc1f00000000a00008f000000001000105535370022d0ac0030222024006ecbc094f91e4002544b8b0004c0c73b93d001a77cc0036d47001850014c000cd0005783a2829c466b4630cc6b001df0006f5bd6b67de50016e57e0d1740f6112f0dd5358c9b3e0006dcb6565527648e000005d42a561ef46d740003a00117298d730d13000f300921830a3250001ca2b6c96a59c6e3490a2aa16051367603682d4f3dc400018387008001fa000fe43e001e0bf308512c13c458bb159ea52c7e038df19d420010475c9f539f73ec89389c318a2f7245c499f668c1e689de3a1874cc8b319e48b89a04c531411a69a110bddb629903319b709bf091c84801722227379ac61a13840703f01c3816c0e0fa460a8229341504f4c8c4231dc849be149da54039739c0620710056d074a923535154fd8520f694878c0c5464e1855f80015e545dd5e9f9705a462400
    rfl rfl rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

#print axioms n20k7

end Rulers
