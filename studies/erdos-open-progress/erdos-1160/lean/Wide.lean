import Std

namespace HeughWide

/-- For c >= 9 the numerator of each margin is nonnegative at a = 3c+64+v.
The multipliers are respectively 10, 100 and 5400, and the gain is 10 bits. -/
def large (a c : Nat) : Prop :=
  2*a ≤ (6*a+25)*c ∧
  50*a*c+100*c*c+1300+150*c*c*c+100*a*(c+2)+101*a*a ≤ 18*c*a*a ∧
  2400*(a+c)*(a+c)+400*a*a*a+5400*(a+15)+8100*c*c*c+
    5400*a*(c+2)+5679*a*a ≤ 400*(a+c)*(a+c)*(a+c)

theorem large_tail (a c : Nat) (hc : 9 ≤ c) (ha : 256 ≤ a) (hb : 4*c ≤ a) :
    large a c := by
  have hh : 3*c+64 ≤ a := by omega
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hc
  unfold large
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.le.intro (k := 4957+727*u+18*u*u+52*v+6*u*v)
    grind
  · apply Nat.le.intro (k := 245341+125814*u+9552*v+5777*u*u+3492*u*v+61*v*v+
      12*u*u*u+108*u*u*v+18*u*v*v)
    grind
  · apply Nat.le.intro (k := 15661101+10513566*u+484422*v+612789*u*u+
      246126*u*v+2721*v*v+6700*u*u*u+8400*u*u*v+1200*u*v*v)
    grind

/-- T and E are bounds on quotient generator rank and excess cohomology. -/
def small (a c T E : Nat) : Prop :=
  let z := 50*((E+T-1)*a+(c+2)*E)+30*(T+c+2)*a+75*c*c*c
  10*(a+T+c+2) ≤ (6*a+25)*c ∧
  25*a*c+50*c*c+650+z+30*a*a ≤ 9*c*a*a ∧
  2400*(a+c)*(a+c)+400*a*a*a+5400*(a+15)+108*z+2025*a*a ≤ 400*(a+c)*(a+c)*(a+c)

theorem small_tail (a : Nat) (ha : 256 ≤ a) :
    small a 5 5 10 ∧ small a 6 11 55 ∧ small a 7 13 78 ∧ small a 8 15 105 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le ha
  unfold small
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · apply Nat.le.intro (k := 5125+20*v)
    grind
  · apply Nat.le.intro (k := 664905+6495*v+15*v*v)
    grind
  · apply Nat.le.intro (k := 72584420+692520*v+1575*v*v)
    grind
  · apply Nat.le.intro (k := 6616+26*v)
    grind
  · apply Nat.le.intro (k := 515894+8318*v+24*v*v)
    grind
  · apply Nat.le.intro (k := 74344440+1017240*v+2775*v*v)
    grind
  · apply Nat.le.intro (k := 8147+32*v)
    grind
  · apply Nat.le.intro (k := 733003+11561*v+33*v*v)
    grind
  · apply Nat.le.intro (k := 116280220+1497720*v+3975*v*v)
    grind
  · apply Nat.le.intro (k := 9678+38*v)
    grind
  · apply Nat.le.intro (k := 891362+14604*v+42*v*v)
    grind
  · apply Nat.le.intro (k := 152508200+1959000*v+5175*v*v)
    grind

/-- Wide direct comparison, cleared by 2160. -/
theorem wide_direct (a c : Nat) (hc : 64 ≤ c) (ha : a ≤ 4*c) :
    270*a*a*a+108*c*c*c+135*a*c*c+2160*a*c+6480*(a+c)+21600+
      960*(a+c)*(a+c) ≤ 160*(a+c)*(a+c)*(a+c) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h := Nat.mul_le_mul_right (110*a*a) ha
  have e : 110*a*a*a = a*(110*a*a) := by grind
  have i : 270*a*a*a = 160*a*a*a+110*a*a*a := by grind
  rw [i,e]
  apply Nat.le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left h _) _) _) _) _) _) _)
  apply Nat.le.intro (k := 1600*a*a+40*u*a*a+1145520*a+40080*u*a+
    345*u*u*a+9263008+509616*u+9024*u*u+52*u*u*u)
  grind

def gaussianProduct (n k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => acc*(2^n-2^i)) 1

def endpoint (m : Nat) : Nat :=
  (List.range m).foldl (fun acc i =>
    let d := i+1
    let w := m-d
    let t := d*(d+1)/2
    let den := gaussianProduct d d * gaussianProduct w w
    acc + (gaussianProduct t w + den - 1)/den) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem prefix_bounds :
    1024*3831524742418168282421553 ≤ endpoint 13 ∧
    1024*2899449725888740595455915669735792 ≤ endpoint 14 ∧
    1024*157098931963117731936946525157659817017344 ≤ endpoint 15 ∧
    1024*700658853996999722109958487704640123671275129274368 ≤ endpoint 16 ∧
    1024*1534690335889480880446652675335291892151187839840304459460910989829 ≤ endpoint 17 ∧
    1024*3579856065793324825720004957266706047580657226355889864620644463583359401984 ≤ endpoint 18 ∧
    2^356 ≤ endpoint 19 := by decide +kernel

/-- Integer interval test, with explicit check that the chosen radius is large enough. -/
def side := 5*2^18

def rectangle (x w y h : Nat) : Bool :=
  let n := side
  let z := n/256
  let Y := min (y+h) (n-x)
  let sq := 2*Y*z+9*z*z/4
  let root := 5*(Nat.sqrt (sq-1)/5+1)
  let r := root + z/2
  let X := x+w
  let b := n-x-y
  let B := 3*((x+2*z-2*r)^2 - z*(X+2*Y) - 4*z*z)
  let m := min X Y
  let env := fun g => min m r*g+(m-r)*(g-B)
  let add := min (env (3*b*b+4*b*y)) (3*b*Y*Y+env (3*b*b))
  decide (sq ≤ root^2) && decide (27*X*X*(n-X)+9*add < 4*n^3)

def checkBox (x w y h : Nat) : Nat → Bool
  | 0 => false
  | k+1 =>
    decide (side < x+y) || rectangle x w y h ||
    (if k%2 == 0 then
       checkBox x w y (h/2) k && checkBox x w (y+h/2) (h/2) k
     else
       checkBox x (w/2) y h k && checkBox (x+w/2) (w/2) y h k)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem covers : checkBox 0 (3*2^18) 0 side 23 = true := by decide +kernel



/-- Entry certificate indexed by (binary exponent, rank) and (ternary exponent, rank).
Only the two rectangular downsets through (8,3) and (1,8) are needed. -/
def tab : List (List Nat) := [
  [1, 1, 3, 1, 27, 30, 1, 729, 7317, 759, 1, 59049, 16003008, 14946714, 59808, 1, 14348907, 314987265513, 7943312637882, 286074756666, 14408715, 1, 10460353203, 55799049138180318, 113977854627880760487, 110831230061410367556, 50240368775211381, 10474761918, 1, 22876792454961, 88961707419141519487917, 44157356175160276310703598461, 3478001437209889329513316406091, 42568092308283598117288038339, 79876368378107179536447, 22887267216879, 1],
  [1, 3, 21, 8, 432, 540, 20, 25758, 277209, 31884, 49, 4546773, 1260499806, 1281800808, 5969238, 119, 2393078823, 51261722121168, 1382703779967516, 57563361977472, 3452992545, 288, 3768051676014, 18705863086765821846, 40156572359062111762260, 44849845430708928557040, 24154651829572041942, 6049380240906, 696, 17776115026114140, 61343984373141513535351641, 31443801602681411606794121823924, 2826989299250388324213931861468659, 41016471319923429288958717320324, 92371763007537067502768619, 31891534904886804, 1681],
  [2, 14, 210, 76, 8676, 10464, 374],
  [1, 8, 129, 46, 5571, 6606, 234],
  [4, 72, 2484, 872, 221256, 260688, 9060],
  [10, 176, 5970, 2084, 523116, 611784, 21202],
  [1, 20, 702, 245, 62694, 73392, 2545],
  [16, 624, 43752, 15008, 7712496, 8869152, 302328],
  [84, 3504, 258264, 88552, 47269152, 54326496, 1852860],
  [74, 2888, 203628, 69620, 35971272, 41185152, 1401866],
  [1, 47, 3543, 1215, 652743, 750390, 25594],
  [256, 19440, 2730960, 924192, 959403168, 1086559872, 36638320],
  [1360, 116824, 17259456, 5846288, 6249481920, 7087156512, 239152432],
  [4820, 432572, 67090068, 22748544, 25261997472, 28705504464, 969751420],
  [1098, 90630, 13118718, 4436440, 4661869968, 5274529032, 177790110],
  [1, 107, 17055, 5790, 6447879, 7336194, 247912],
  [8192, 1310720, 384335328, 129260672, 278251069824, 312900919680, 10498629568],
  [87296, 14108272, 4100109216, 1378261344, 2931554447712, 3293710771392, 110472289616],
  [618320, 112380328, 34130187864, 11483790992, 25026478748784, 28155913038240, 944849187352],
  [1129172, 215929140, 70038887796, 23592805544, 54208382451192, 61115375172432, 2052978046344],
  [33866, 5920638, 1754084430, 589723324, 1254801002796, 1410053157528, 47284810288],
  [1, 238, 79311, 26750, 61285158, 69185544, 2324684],
  [524288, 173457408, 102930022272, 34479143808, 149539595366016, 167285477664768, 5595254310336],
  [44703744, 13442673152, 7548921167904, 2526651861696, 10541186027330112, 11776283852068224, 393699863621856],
  [316667136, 105959359840, 62762440611456, 21022978566272, 90668043845375328, 101426725083875136, 3392350858714320],
  [2313162576, 884167799664, 549557180649216, 184215560660672, 814636075830733008, 912170802380767200, 30517863584242088],
  [1110850260, 451927730336, 304578760052940, 102214876680504, 482540040540340992, 541517649278059296, 18133282632019412],
  [2131018, 788762060, 477802905678, 160107757836, 689005856056968, 771092694820992, 25787673520958],
  [1, 520, 359397, 120724, 565712964, 635409528, 21280403],
  [67108864, 45388136448, 54604283170560, 18251909920512, 160103910050122752, 178603431727090176, 5964451911255040],
  [366213595136, 207602646843392, 225592940796263424, 75341461621630976, 616364723953985007744, 686544479099684942592, 22916282386365290432],
  [1297113292800, 796476007021568, 905020568132862432, 302372866941505024, 2543299749837248667840, 2834931261763315363968, 94645627801482864032],
  [18949744489728, 13097551134171584, 15786296285029607376, 5277376808563246720, 46065951956171565416160, 51400131642286279797312, 1716539734929654103824],
  [72802995801936, 58379943683082096, 74133288267066763824, 24798234456104770464, 222056711236408726339200, 247973809847422599418752, 8282953858006067618528],
  [4470179510996, 3847094004862864, 5353227084541383780, 1792254468577327032, 17289695180166033913632, 19339993930148488470144, 646398886685586378152],
  [270566474, 211168137552, 261144659227338, 87339965703196, 759509157518751024, 847900973560327296, 28315549989969668],
  [1, 1121, 1596675, 534928, 5104735110, 5713637772, 190984932]]

def ix (v d : Nat) := v*(v-1)/2 + d
def charge (a b i j : Nat) := ((tab[ix a i]?).getD [])[ix b j]?.getD 0

def dimCap (p r t : Nat) :=
  r*(r+1)/2 + if p=2 then min (r*t) (t*(t-1)/2) else r*t

def gauss (p n x : Nat) : Nat :=
  let num := (List.range x).foldl (fun z i => z*(p^(n-i)-1)) 1
  let den := (List.range x).foldl (fun z i => z*(p^(i+1)-1)) 1
  num/den

def layers (p v d primeTo : Nat) (prev : Nat → Nat → Nat) : Nat :=
  (List.range v).foldl (fun acc h =>
    let e := h+1
    let mods := if p=2 ∧ e=1 then 1 else primeTo/e
    let w := v-e
    acc + mods*((List.range (min d e+1)).foldl (fun z x =>
      let r := d-x
      if r > w ∨ (r=0 ∧ (w>0 ∨ x<e)) then z
      else z + prev w r * gauss p e x * p^((e-x)*dimCap p r (w-r))) 0)) 0

def consistent (a b i j : Nat) :=
  let x := layers 2 a i (3^b) (fun w r => charge w b r j)
  let y := layers 3 b j (2^a) (fun w r => charge a w i r)
  decide (charge a b i j = x+y+(if a+b=0 then 1 else 0))

def dims (n : Nat) := if n=0 then [0] else (List.range n).map Nat.succ

def lattice (a b : Nat) :=
  (List.range (a+1)).all fun u =>
    (List.range (b+1)).all fun v =>
      (dims u).all fun i =>
        (dims v).all fun j => consistent u v i j

def subtotal (a b : Nat) :=
  (dims a).foldl (fun z i => (dims b).foldl (fun w j => w+charge a b i j) z) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem exceptional :
    lattice 8 3 = true ∧ lattice 1 8 = true ∧
    subtotal 8 3 = 621572868794552850466082 ∧
    subtotal 1 8 = 2899449725888740595455915669735792 := by decide +kernel


/-- Summing a per-rank allocation with ten additional bits. -/
theorem rank_accounting (rows : List Nat) (w budget : Nat) (space : rows.length ≤ 2^w)
    (bound : ∀ n ∈ rows, 2^(10+w)*n ≤ budget) : 1024 * rows.sum ≤ budget := by
  have aux : 2^(10+w) * rows.sum ≤ rows.length * budget := by
    clear space
    induction rows with
    | nil => simp
    | cons u us ih =>
      have one := bound u (by simp)
      have many := ih (by intro x hx; exact bound x (by simp [hx]))
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.left_distrib]
      exact Nat.le_trans (Nat.add_le_add one many) (by omega)
  have h := Nat.le_trans aux (Nat.mul_le_mul_right budget space)
  rw [Nat.pow_add, Nat.mul_comm (2^10), Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

/-- The excess cohomology bound never exceeds J(j) when j=t+h.
The form avoids division by two. -/
theorem paired_bound (t h : Nat) :
    t*(t-1)+min (2*t*h) (h*(h-1)) ≤ (t+h)*(t+h-1) := by
  apply Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _)
  cases t with
  | zero => simp
  | succ i =>
    cases h with
    | zero => simp
    | succ j =>
      apply Nat.le.intro (k := 2*(i+1)*(j+1))
      grind

/-- The endpoint choice for a truncated integer quadratic, written without subtraction. -/
theorem vertex (n T t : Nat) (ht : t ≤ T) :
    let b := min T ((n+1)/2)
    t*n+b*b ≤ b*n+t*t := by
  intro b
  by_cases h : b=t
  · simp only [h,Nat.le_refl]
  by_cases l : t ≤ b
  · have d : t+b ≤ n := by unfold b at *; omega
    have h₁ := Nat.mul_le_mul_left (b-t) d
    have h₂ : (b-t)*(t+b)+t*t = b*b := by
      have h₃ := Nat.sub_add_cancel l
      grind
    have h₄ : (b-t)*n+t*n = b*n := by rw [← Nat.add_mul,Nat.sub_add_cancel l]
    omega
  · have d : n ≤ t+b := by unfold b at *; omega
    have h₁ := Nat.mul_le_mul_left (t-b) d
    have hh : b ≤ t := by omega
    have h₂ : (t-b)*(t+b)+b*b = t*t := by
      have h₃ := Nat.sub_add_cancel hh
      grind
    have h₄ : (t-b)*n+b*n = t*n := by rw [← Nat.add_mul,Nat.sub_add_cancel hh]
    omega


def ceilLog (x : Nat) := if x ≤ 1 then 0 else (x-1).log2+1
def fact (n : Nat) := (List.range n).foldl (fun z j => z*(j+1)) 1

def widthCap (c p : Nat) :=
  (List.range c).foldl (fun u h => if p^h < 2^c then h else u) 0

def chief (a c : Nat) :=
  let u := widthCap c 3
  let s := min (a/2) (widthCap c 15)
  let h := s*ceilLog (2*c)
  let seed := if s=0 then 0 else (u+1)*ceilLog (s+1)+h+((h+1)^2+3)/4+2
  (c^3+19)/20 + a*u+2*(a+u)+ceilLog (fact (a+u)/(fact a*fact u))+seed

def J (x : Nat) := x*(x-1)/2
def towerBound (a d : Nat) :=
  let w := a-d
  let k := min w (2*d+2)
  w * J (d+1)+k*(k-1)*(k-2)/6 + d*(J w-J k)

def cap (a : Nat) :=
  (List.range (a+1)).foldl (fun z d => max z (towerBound a d)) 0

def inventoryCheck (c : Nat) :=
  let j := 2*c-1
  decide (2*(cap j+chief j c+ceilLog (j+1)) ≤ 3*c*c*c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem inventory :
    ((List.range 59).all fun i => inventoryCheck (i+5)) = true ∧
    cap 14 + chief 14 5 = 346 := by decide +kernel

end HeughWide
