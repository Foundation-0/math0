import Init
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def Safe (k n : Nat) (c : Nat → Bool) :=
  ∀ x y z w, 0 < x → x ≤ n → 0 < y → y ≤ n → 0 < z → z ≤ n →
    0 < w → w ≤ n → x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    x+y = z+k*w → c x = c y → c x = c z → c x = c w → False

def Exact (k n : Nat) :=
  (∃ c, Safe k (n-1) c) ∧ ∀ c, ¬ Safe k n c

def val (p u : Nat) := p/10000*u*u + p/100%100*u + p%100
def lt (p q : Nat) : Bool :=
  decide (p/10000 ≤ q/10000 ∧ p/100%100 ≤ q/100%100 ∧ p%100 < q%100)
def diff (p q : Nat) := lt p q || lt q p
def inside (n p : Nat) := lt 0 p && (lt p n || p == n)
def edge (k d n x y z w : Nat) :=
  inside n x && inside n y && inside n z && inside n w &&
  diff x y && diff x z && diff x w && diff y z && diff y w && diff z w &&
  decide (w/10000 = 0 ∧ x%100+y%100 = z%100+k*(w%100) ∧
    x/100%100+y/100%100 = z/100%100+k*(w/100%100)+d*(w%100) ∧
    x/10000+y/10000 = z/10000+d*(w/100%100))

theorem less {p q : Nat} (h : lt p q) (u : Nat) : val p u < val q u := by
  simp [lt] at h
  have a := Nat.mul_le_mul_right u (Nat.mul_le_mul_right u h.1)
  have b := Nat.mul_le_mul_right u h.2.1
  unfold val
  omega

theorem bounds {p n : Nat} (h : inside n p) (u : Nat) :
    0 < val p u ∧ val p u ≤ val n u := by
  simp [inside] at h
  have a := less h.1 u
  rw [show val 0 u = 0 by simp [val]] at a
  rcases h.2 with b|b
  · exact ⟨a,Nat.le_of_lt (less b u)⟩
  · exact ⟨a,by simp [b]⟩

theorem neV {p q : Nat} (h : diff p q) (u : Nat) : val p u ≠ val q u := by
  simp [diff] at h
  exact h.elim (fun a => Nat.ne_of_lt (less a u)) (fun a => Nat.ne_of_gt (less a u))

theorem valid {k d n x y z w u : Nat} {c : Nat → Bool}
    (s : Safe (k+d*u) (val n u) c) (h : edge k d n x y z w)
    (b : Bool) (a₁ : c (val x u) = b) (a₂ : c (val y u) = b)
    (a₃ : c (val z u) = b) (a₄ : c (val w u) = b) : False := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,hw⟩,a⟩,b'⟩,e⟩,f⟩,g⟩,i⟩,j,l,m,o⟩ := h
  apply s _ _ _ _ (bounds hx u).1 (bounds hx u).2 (bounds hy u).1 (bounds hy u).2
    (bounds hz u).1 (bounds hz u).2 (bounds hw u).1 (bounds hw u).2
    (neV a u) (neV b' u) (neV e u) (neV f u) (neV g u) (neV i u) _
    (a₁.trans a₂.symm) (a₁.trans a₃.symm) (a₁.trans a₄.symm)
  unfold val
  rw [j]
  have := congrArg (fun r => r*u) m
  have := congrArg (fun r => r*u*u) o
  grind

inductive T where
| stop (i : Nat)
| fork (i : Nat) (l r : T)
| step (q : Nat) (t : T)
open T

def put (s i : Nat) := s ||| 2^i
def OK (c : Nat → Bool) (s : Nat) (b : Bool) :=
  ∀ i, s.testBit i → c i = b

theorem addBit {c s b i} (h : OK c s b) (e : c i = b) : OK c (put s i) b := by
  intro j hj
  simp [put,Nat.testBit_or,Nat.testBit_two_pow] at hj
  exact hj.elim (h j) (fun a => a ▸ e)

def run (k d n : Nat) (p : Nat → Nat) : T → Nat → Nat → Bool
| stop i, r, b => r.testBit i && b.testBit i
| fork i l t, r, b => run k d n p l (put r i) b && run k d n p t r (put b i)
| step q t, r, b =>
  let x := q%100
  let y := q/100%100
  let z := q/10000%100
  let w := q/1000000%100
  let i := q/100000000%100
  let f := q/10000000000 == 0
  let s := put (if f then r else b) i
  edge k d n (p x) (p y) (p z) (p w) &&
    s.testBit x && s.testBit y && s.testBit z && s.testBit w &&
    (if f then run k d n p t r (put b i) else run k d n p t (put r i) b)

theorem sound {k d n u p t r b c} (s : Safe (k+d*u) (val n u) c)
    (h : run k d n p t r b) (a : OK (fun i => c (val (p i) u)) r true)
    (e : OK (fun i => c (val (p i) u)) b false) : False := by
  induction t generalizing r b with
  | stop i =>
    simp [run] at h
    exact Bool.noConfusion ((a i h.1).symm.trans (e i h.2))
  | fork i l t ih jh =>
    simp only [run,Bool.and_eq_true] at h
    cases j : c (val (p i) u) with
    | true => exact ih h.1 (addBit a j) e
    | false => exact jh h.2 a (addBit e j)
  | step q t ih =>
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨v,x⟩,y⟩,z⟩,w⟩,next⟩ := h
    split at next <;> rename_i f
    · simp only [ite_eq_left f] at x y z w
      cases j : c (val (p (q/100000000%100)) u) with
      | false => exact ih next a (addBit e j)
      | true =>
        have g := addBit a j
        exact valid s v true (g _ x) (g _ y) (g _ z) (g _ w)
    · simp only [ite_eq_right f] at x y z w
      cases j : c (val (p (q/100000000%100)) u) with
      | true => exact ih next (addBit a j) e
      | false =>
        have g := addBit e j
        exact valid s v false (g _ x) (g _ y) (g _ z) (g _ w)

def chain (l : List Nat) (t : T) := l.foldr step t
def tab (l : List Nat) (i : Nat) := l[i]?.getD 0

theorem upper {k d n : Nat} (p : Nat → Nat) (t : T)
    (h : run k d n p t 1 0) (u : Nat) : ∀ c, ¬ Safe (k+d*u) (val n u) c := by
  intro c s
  let f := fun x => c x == c (val (p 0) u)
  have sf : Safe (k+d*u) (val n u) f := by
    intro x y z w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 i j l
    have inj (x y z : Bool) (g : (x == z) = (y == z)) : x = y := by
      cases x <;> cases y <;> cases z <;> first | rfl | contradiction
    exact s x y z w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      (inj _ _ _ i) (inj _ _ _ j) (inj _ _ _ l)
  apply sound sf h
  · intro i hi
    rw [show 1 = 2^0 by rfl,Nat.testBit_two_pow] at hi
    simp at hi
    simp [f,hi]
  · simp [OK]

theorem low (m n : Nat) (hm : 0 < m) (hn : 2*n ≤ 2*m*(m+2)+m+5) :
    ∃ c, Safe (2*m) (n-1) c := by
  refine ⟨fun x => decide (x ≤ m+1), ?_⟩
  intro x y z w a b c d e f g h i j l o p q v r s t
  simp at r s t
  by_cases u : x ≤ m+1
  · have := Nat.mul_le_mul_left (2*m) g
    by_cases hw : w = 1
    · subst w
      omega
    · have := Nat.mul_le_mul_left (2*m) (show 2 ≤ w by omega)
      omega
  · by_cases hw : w = m+2
    · subst w
      omega
    · have H := Nat.mul_le_mul_left (2*m) (show m+2+1 ≤ w by omega)
      rw [Nat.mul_add, Nat.mul_one] at H
      omega

def trial (k n : Nat) (c : Nat → Bool) :=
  (List.range 9).all fun w => (List.range n).all fun i => (List.range n).all fun j =>
    let x := i+1
    let y := j+1
    let z := x+y-k*w
    decide (0 < w → w ≤ n → 0 < z → z ≤ n → x ≠ y → x ≠ z → x ≠ w →
      y ≠ z → y ≠ w → z ≠ w → c x = c y → c x = c z → c x = c w → False)

theorem small (k n : Nat) (c : Nat → Bool) (h : trial k n c) (a : 2*n ≤ k*9) :
    Safe k n c := by
  intro x y z w hx bx hy by' hz bz hw bw
  intro i j l o p q eq
  have hw' : w < 9 := by
    by_cases b : 9 ≤ w
    · have := Nat.mul_le_mul_left k b
      omega
    · omega
  simp only [trial,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have H := h w hw' (x-1) (by omega) (y-1) (by omega)
  rw [Nat.sub_add_cancel hx,Nat.sub_add_cancel hy] at H
  rw [show x+y-k*w = z by omega] at H
  exact H hw bw hz bz i j l o p q
theorem up1 (u : Nat) : ∀ c, ¬ Safe (2+0*u) (val 10 u) c :=
  upper (tab [1,2,3,4,5,6,7,8,9,10]) (fork 2 (fork 4 (chain [102000401,500050402,902040900,300040302,10305010903] (stop 3)) (fork 8 (chain [700080702,302030800,10104010703,10504030705,902050901,1050800] (stop 0)) (fork 6 (chain [500060502,700070602,10101080704,10304030705,103000601] (stop 1)) (chain [10504050806,10906040908,205000902] (stop 2))))) (fork 3 (fork 6 (chain [103000601,800080603,10901080902,406000904,10701080704,300090703] (stop 3)) (fork 5 (chain [805000803,10702080706,900090703,10101080902,404010703,10806040908] (stop 8)) (chain [10705020706,10402050604,900090703,104010703,10102050901] (stop 1)))) (fork 4 (fork 1 (chain [701040700,10902070903,606000904,10505020706,10802080706,1050800] (stop 0)) (chain [10603010602,906000904,10702070903,10502050901,10801080902,604050806] (stop 6))) (chain [10503020504,10101030402,10804020803,1050800] (stop 0))))) (by decide +kernel) u
theorem up2 (u : Nat) : ∀ c, ¬ Safe (4+0*u) (val 14 u) c :=
  upper (tab [1,2,3,4,5,6,7,8,9,10,11,12,13,14]) (fork 4 (fork 1 (chain [1101041100,301000403] (fork 2 (chain [1202011200,901040902,501020504,10903051109] (stop 9)) (chain [10603021106,500060504,700070604,10903051109,11003021007,1200101201,601091006] (stop 6)))) (fork 6 (chain [500060504,700070604,10901070905,303000906,1004001009,10203021007,1204021209,10801081005,200080902] (stop 2)) (fork 10 (chain [904001009,1100111004,10201061102,300030402,10503051109,502041005] (stop 5)) (chain [10901091006,10301061003,200030402,11101061102,503051109,803041108,10501081005] (stop 5))))) (fork 2 (fork 1 (chain [1202011200,501000502] (fork 3 (chain [601020603,802000803,11304061312,203001302] (stop 2)) (fork 11 (chain [1300111301,10604061312,201061102] (stop 2)) (chain [10903051109,10803041108,200080902] (stop 2))))) (fork 8 (chain [900080902,302000803,11301091303,11203011204,200121302] (stop 2)) (chain [11101081104,10501050804,1205001211,10303011204,603021106,1303001302,903051109,11204061312] (stop 12)))) (fork 1 (fork 10 (chain [1200101201,10904021209,601091006,11304061312,1100111301,301091303,10603021106] (stop 6)) (chain [11104021110,10502041005,1300111301,1205001211,10904021209,10604061312,303000906,701070905,800080605,10703021007] (stop 7))) (chain [10901040902,10501020504] (fork 11 (chain [1205001211,303051109,10403011204] (stop 4)) (chain [10801081104,11004021110,600080605,10303021106,10201061102] (stop 2))))))) (by decide +kernel) u
theorem up3 (u : Nat) : ∀ c, ¬ Safe (6+0*u) (val 20 u) c :=
  upper (tab [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]) (fork 1 (fork 2 (chain [1602001601,400010402,1301021300,1802011800] (fork 3 (chain [700030701,600030602,11904061916,1001021003,102031901] (stop 1)) (chain [11403041413,1100111402,1700141702,11003101716,600061001,11704061817] (stop 17)))) (fork 4 (chain [1501041500,800040801,10602061508,1000061001,10303021510,1903001904,300040603] (stop 3)) (fork 3 (chain [700030701,11402041407,1031400] (stop 0)) (chain [11602031604,1200121601,10902041209,501051600,11802051804,11002051210,1400141009,10702041407,1071800] (stop 0))))) (fork 2 (fork 14 (chain [1700141702,1100111402,302001403,11303011311,1600131602,1000101302,11603101716] (stop 16)) (fork 6 (chain [1102001106,300030602,11303011311,1600131602,10404011614,11003011410,200101302] (stop 2)) (chain [11901141906] (fork 4 (chain [1004001910,303001904,11003011410] (stop 10)) (chain [11604011614,11301061304,1000101302,200131602] (stop 2)))))) (fork 4 (fork 3 (chain [1903001904,600040603,11401141906,1500141504,10802061508,1303041413,903001409,10901131509] (stop 9)) (chain [11001021003,11902031901,1004001910] (stop 10))) (chain [10901020904,11402011404,303001409,1000141009,11503021510,10301021003] (stop 3))))) (by decide +kernel) u
theorem up4 (u : Nat) : ∀ c, ¬ Safe (8+0*u) (val 28 u) c :=
  upper (tab [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28]) (fork 2 (fork 3 (chain [1902001903,600020603,2502032500,800030802] (fork 1 (chain [1201001203,900030901,1401021403,2402032401,2302012300,1701031700,1301001302,2002012003,1501031502,10404062419,500020504,12605062625,2102032104,1000041001,1101001104,2042600] (stop 0)) (chain [11601162506,11301131908,11101111906,900091303,1503021615,1100161311] (stop 11)))) (fork 1 (chain [600010602,2302012300,1301001302,11303062313] (stop 13)) (fork 15 (chain [702001507,11801071803,2000152002,12403012407,1602182416,11603072016] (stop 16)) (chain [10401041503,2602042600,500020504,10601061505,11601051603,602001606] (stop 6))))) (fork 1 (fork 3 (chain [1201001203,900030901,1701031700,11402091714,11902091912,100141901] (stop 1)) (fork 15 (chain [2100152101,10402032104,1000041001,1101001104,11102102111] (stop 11)) (chain [11002031510,11603021615,1100111601,400041001,11102041511] (stop 11)))) (fork 3 (fork 19 (chain [1103001911,1500151903,10402041511,800040803,10802011508] (stop 8)) (chain [10402011904,800040803,11301131908,11502011508,900091303,10801020908] (stop 8))) (chain [11401021403,12402032401,12002012003,1100242011,11501031502,2200221514,10301112203] (stop 3))))) (by decide +kernel) u
theorem up5 (u : Nat) : ∀ c, ¬ Safe (10+0*u) (val 41 u) c :=
  upper (tab [1,2,3,4,5,6,7,8,9,11,12,13,16,17,18,19,21,22,23,24,26,27,28,29,30,31,36,38,39,41]) (fork 1 (fork 2 (chain [1701021700,2302002301,900020901,10303092317,1801031800,2903012900,1601031602,1301001303,2703002702,2803012802,2102002103,1501021503,800020803,10606082927,400010604,2603022606,10505042721,1901061902,500020605] (stop 5)) (fork 3 (chain [1801031800,2903012900,1301001303,11902131918,1400141903,701071903,2400192403,1200121901,10404022418,1601041603,1500151904,600010604,11202061612] (stop 12)) (fork 4 (chain [600010604,1201001204,11602061612,2601162604,10603022606] (stop 6)) (chain [12502042503,12703022704,1501152700,2400242701,11202041512,11904032419,100121901] (stop 1))))) (fork 2 (fork 3 (chain [2703002702,2102002103,800020803,11201122108,1800121802,10401182704,2502042503,2002002004,1502041512,700020704,10701152507] (stop 7)) (fork 4 (chain [2002002004,700020704,11203012012,1502041512,11901071903,1702121917,1800121802,12501152507,10501051703,10601061803,1602061612,500020605] (stop 5)) (chain [11501031504,11601041603,1000161510,12201102203,2800282216,1602152216] (stop 16)))) (fork 3 (fork 19 (chain [1400141903,10401021404,2404032419,11101112402,1500151904,1600191611,11401151614] (stop 14)) (chain [10601061902,12901192902,10702011907,603072906] (stop 6))) (chain [12803012802,11501021503,11601031602,1000161510,12201102203,1600282216] (stop 16))))) (by decide +kernel) u
theorem up6 (u : Nat) : ∀ c, ¬ Safe (12+4*u) (val 42953 u) c :=
  upper (tab [1,2,3,101,102,103,104,204,205,206,207,208,209,306,308,309,310,409,410,411,413,414,416,42537,42538,42539,42540,42541,42543,42641,42642,42643,42645,42743,42744,42745,42746,42846,42847,42849,42949,42950,42951,42952,42953]) (fork 6 (fork 5 (chain [2505062500,3606003605,2000062005,10909203625,4106054100,2905092900,3106003109,1600061609,10101254120,4206094205,2405092406,3806003801,11010164231,3005103000,1100011109,10811084241,1400051410,3406053410,1900091910,4306104305,10311034138,3906103909,1200011208,1500061510,4406094403,14311124443] (stop 43)) (fork 10 (chain [3006003010,1500061510] (fork 9 (chain [1600061609,2000102009,1900091910,3906103909,3106003109,13005393130] (stop 30)) (chain [12505152509,3610003625,3800253806,1606002516,12305383623,12605162609,1900252619,3706233725,3510003526,1800232518,12905192909,10705183007,2106102921,3900293907,13105393130,1400253114,4200314206,3406253431,12405373424,14105413430,2000252420,2410074124] (stop 24)))) (fork 31 (chain [4200314206,906003109] (fork 25 (chain [1400253114,3800253806,1606002516,3406253431,13610093634,12605162609,1900252619,1506002615,3006263630,13010154230] (stop 30)) (chain [12609102625,11505152509,1506002615] (stop 15)))) (chain [12105213110,13410053431,400062104,12705102704,3900273906,12410053924,2500272521,13005393130,900243409,11505152509,2606002615,12509102625] (stop 25))))) (fork 5 (fork 10 (chain [3005103000,1400051410,10406043014,1900041905,2705102704,13506143519,4100354110,12606304126,3900263905,2610003526] (stop 26)) (fork 39 (chain [2600263905,2105213900,12906102921,905092900,700293907,12509102625,4100294105,12410074124,13006304126,1900242519,3105393130,13510063531,2505353025] (stop 25)) (chain [11106113910,10906103909,2905092900,100011109,2100112109,12106102921] (stop 21)))) (fork 10 (fork 9 (chain [2000102009,1900091910,13305193306,12606052619,13505203506,2610003526] (stop 26)) (chain [14206094205,12405092406] (fork 25 (chain [1900242519,3610003625,12905192909,13305193306,12606052619,3510003526,2000252420,11406143519,3100253114,10605203506] (stop 6)) (chain [11505152509,3010154230,13505353025,2610003526,13606263630,4100354110,12606304126] (stop 26))))) (chain [13406053410,14306104305] (fork 9 (chain [2400243409,11505152410,13910053924,1500394315] (stop 15)) (chain [14206094205,12405092406,13906103909,1500394315,13606103615,12505152509,2000252420,1900242519,12905192909,13305193306,12606052619,13505203506,700293907,1700333617,13205203207,2100353321,13105213110,1300253213,1400253114,12805202813,2200282522,14006174014,200264002,100254001,11901022219] (stop 19))))))) (by decide +kernel) u
theorem up7 (u : Nat) : ∀ c, ¬ Safe (14+4*u) (val 43369 u) c :=
  upper (tab [1,2,3,4,102,103,104,105,106,206,207,208,209,211,309,310,311,312,412,413,414,415,417,42952,42953,42954,42955,43055,43057,43058,43158,43159,43160,43161,43262,43263,43264,43265,43365,43366,43367,43368,43369]) (fork 7 (fork 6 (chain [1900061907,4007004006,2306002307,10101234019,2806012800,1700011706,4107014106,11111174028,1500061511,3607013611,3506113500,3907063911,3106113107,11010193123,1200011210,1600071611,2706102711,10512053935,3006103007,3707013710,3406103400,4207014205,2506072510,10412043934,1800051807,10212023736,11312134241,3807043810,10912094038,900021309] (stop 9)) (fork 11 (chain [1600071611,3507003511] (fork 28 (chain [3211073228,3900283907,2007002820,13406393432,3707283734,10406163704,2611073426,1507043415,1207003412,2400243407,10106123501,10512053935,3607013611,10212023736,2107012821,11806162618,4207014205,700051807] (stop 7)) (chain [13406353428,1207003412,2400243407,10106123501,3607013611,13706373628,2611073426,1907113719,1007013710,11806162618,12006202819,500051807,13912053935,10906102809,2007093420] (stop 20)))) (fork 28 (chain [3900283907,2007002820,13406203411,13211203932,1207003412,2400243407,3707283734,11606112416,1607003216] (stop 16)) (chain [11006112810,11206122811,100011210,3407003412,13506353428,12006203411,2007103520] (stop 20))))) (fork 6 (fork 11 (chain [1500061511,3506113500] (fork 10 (chain [3406103400,10407043415,2706102711,1900101911,2806112810,13407273534] (stop 34)) (chain [12007103520,14007104015,3406203411,3300334011,12707273534,10407043415,400274004] (stop 4)))) (fork 1 (chain [2806012800,13211073228,1700011706,14011174028,2600264001,13411073426,1006103400,14107264128,2900294106,3906393432,12911173929] (stop 29)) (chain [13607013611] (fork 37 (chain [2100373621,12807012821,2806373628] (stop 28)) (chain [11907113719,11007013710,3406103400,12807283734,12611073426,1806192818,2006202819,906102809,12007093420] (stop 20)))))) (fork 10 (fork 11 (chain [1900101911] (fork 28 (chain [3500283511,11706173507,1500111715,800081711,13607063615,1400101714,4011174028,13707063714,13106193115,2100373621,3900313910,13806213808,1100313811] (stop 11)) (chain [12006202819,10806082807,1700081711,11806192818,13506173507,3700353718,13407283734,13606373628,3411203634] (stop 34)))) (chain [13907063911,13106113107,1000313910] (stop 10))) (chain [12506072510,13006103007,14007064010] (fork 11 (chain [3300334011,11706173310,800081711,2811174028,10906102809,1500111715,10706082807] (stop 7)) (chain [12706102711,400274004,12806112810,1600252816,13907063911,13106113107,12406112416,13706163704,1700242717,13807043810,13506173507,13306173310,1800353718,2200333022,12606162618,100264001,300263803,13607013611,14107014106,2100373621,12101032221] (stop 21))))))) (by decide +kernel) u

theorem even0 (u : Nat) :
    Exact (4*(u+3)) (4*(u+3)*(u+3)+5*(u+3)+2) := by
  constructor
  · rw [show 4*(u+3) = 2*(2*(u+3)) by omega]
    apply low <;> grind
  · have h := up6 u
    unfold val at h
    grind

theorem even2 (u : Nat) :
    Exact (4*(u+3)+2) (4*(u+3)*(u+3)+9*(u+3)+6) := by
  constructor
  · rw [show 4*(u+3)+2 = 2*(2*(u+3)+1) by omega]
    apply low <;> grind
  · have h := up7 u
    unfold val at h
    grind

theorem k2 : Exact 2 10 :=
  ⟨⟨_, small 2 9 (fun x => decide (x%2 = 1)) (by decide +kernel) (by decide)⟩, up1 0⟩
theorem k4 : Exact 4 14 :=
  ⟨⟨_, small 4 13 (fun x => decide (x ≤ 4 ∨ x = 8)) (by decide +kernel) (by decide)⟩, up2 0⟩
theorem k6 : Exact 6 20 :=
  ⟨⟨_, small 6 19 (fun x => decide (x ≤ 4 ∨ x = 6 ∨ x = 18)) (by decide +kernel) (by decide)⟩, up3 0⟩
theorem k8 : Exact 8 28 := ⟨low 4 28 (by decide) (by decide), up4 0⟩
theorem k10 : Exact 10 41 :=
  ⟨⟨_, small 10 40 (fun x => decide (x ≤ 6 ∨ x = 10 ∨ x = 40)) (by decide +kernel) (by decide)⟩, up5 0⟩

-- Direct formulations of the residue-class and unified even thresholds.
theorem exact4t (t : Nat) (ht : 2 ≤ t) :
    Exact (4*t) (4*t*t+5*t+2) := by
  by_cases h : t = 2
  · subst t
    exact k8
  · obtain ⟨u, rfl⟩ : ∃ u : Nat, t = u+3 := ⟨t-3, by omega⟩
    exact even0 u

theorem exact4tPlus2 (t : Nat) (ht : 3 ≤ t) :
    Exact (4*t+2) (4*t*t+9*t+6) := by
  obtain ⟨u, rfl⟩ : ∃ u : Nat, t = u+3 := ⟨t-3, by omega⟩
  exact even2 u

theorem exactEven (m : Nat) (hm : 6 ≤ m) :
    Exact (2*m) (m*m+(5*m+1)/2+2) := by
  let t := m/2
  by_cases h : m%2 = 0
  · have e : m = 2*t := by omega
    have ht : 2 ≤ t := by omega
    rw [e, show 2*(2*t) = 4*t by omega]
    have hc : (5*(2*t)+1)/2 = 5*t := by omega
    rw [hc, show 2*t*(2*t) = 4*t*t by grind]
    exact exact4t t ht
  · have e : m = 2*t+1 := by omega
    have ht : 3 ≤ t := by omega
    rw [e, show 2*(2*t+1) = 4*t+2 by omega]
    have hc : (5*(2*t+1)+1)/2 = 5*t+3 := by omega
    rw [hc, show (2*t+1)*(2*t+1)+(5*t+3)+2 = 4*t*t+9*t+6 by grind]
    exact exact4tPlus2 t ht

-- The coefficient one completes the finite odd boundary.
theorem k1 : Exact 1 11 := by
  constructor
  · refine ⟨fun x => decide (x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9), ?_⟩
    intro x y z w hx bx hy by' hz bz hw bw i j l o p q eq a b c
    have h : ∀ x y z w : Fin 10,
        let X := x.val+1
        let Y := y.val+1
        let Z := z.val+1
        let W := w.val+1
        let colour := fun r : Nat => decide (r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9)
        X ≠ Y → X ≠ Z → X ≠ W → Y ≠ Z → Y ≠ W → Z ≠ W →
        X+Y = Z+W → colour X = colour Y → colour X = colour Z → colour X = colour W → False := by
      decide +kernel
    have H := h ⟨x-1, by omega⟩ ⟨y-1, by omega⟩ ⟨z-1, by omega⟩ ⟨w-1, by omega⟩
    dsimp at H
    rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, Nat.sub_add_cancel hz, Nat.sub_add_cancel hw] at H
    exact H i j l o p q (by omega) a b c
  · exact upper (k := 1) (d := 0) (n := 11) (tab [1,2,3,4,5,6,7,8,9,10,11]) (fork 3 (fork 4 (chain [101030400,703040700] (fork 5 (chain [202030500,803050800,904050900,10602060701,1004061000,10102070801] (stop 1)) (fork 6 (chain [202040600,903060900,1004061000,10802070801,10102091001] (stop 1)) (chain [10202050601,11005061001,802081000,903091002,10506070805] (stop 5))))) (fork 7 (chain [1003071000] (fork 6 (chain [101060700,903060900,10202091001,502030500,802060800,10104050801] (stop 1)) (chain [10806081004,101070800,503050800,10202040501,902070900,10104060901] (stop 1)))) (fork 8 (chain [503050800,10204050702,101020300,602060800,1002081000,10904060901,10104071001] (stop 1)) (chain [10505070804,202030500,10102070801,601050600,10204060802] (stop 2))))) (fork 6 (fork 4 (chain [202040600,1004061000,10903091002,504050900,104060901,10703050701,10803081001,406070904] (stop 4)) (fork 7 (chain [101060700,10202030401,502050700,802060800,902070900,10104050801] (stop 1)) (chain [10804070803,202060800,10102030401,501050600,901080900,10203040502] (stop 2)))) (fork 5 (fork 4 (chain [101040500,904050900,10803060801,10703070901,202050700,11002091001,405070804] (stop 4)) (chain [10103040601,10704060703,202050700,801070800,10204060802] (stop 2))) (chain [10203050602,10404050603,10805060803,1002081000,10105061001,701070800,901080900,10305070903] (stop 3))))) (by decide +kernel) 0
