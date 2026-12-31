import Init

namespace Mixed

def APFree (c : Nat → Nat) (N k col : Nat) : Prop :=
  ∀ a d, d > 0 → a + (k - 1) * d < N → ∃ j < k, c (a + j * d) ≠ col

def atColour : List Nat → Nat → Nat
  | [], _ => 0
  | k :: _, 0 => k
  | _ :: ks, i+1 => atColour ks i

def Valid (ks : List Nat) (N : Nat) (c : Nat → Nat) : Prop :=
  (∀ i < N, c i < ks.length) ∧
  (∀ col < ks.length, APFree c N (atColour ks col) col)

def Forces (ks : List Nat) (n : Nat) : Prop :=
  ∀ c : Nat → Nat, ¬ Valid ks n c

def WGe (ks : List Nat) (b : Nat) : Prop := ∀ n, Forces ks n → b ≤ n

def digit (word i : Nat) : Nat := Nat.mod (Nat.shiftRight word (Nat.mul 3 i)) 8


def missing (c : Nat → Nat) (a d col : Nat) : Nat → Bool :=
  Nat.rec false fun j prev => !(Nat.beq (c (Nat.add a (Nat.mul j.succ d))) col) || prev

def every (p : Nat → Bool) : Nat → Bool :=
  Nat.rec true fun a prev => p a && prev

def row (ks : List Nat) (N : Nat) (c : Nat → Nat) (a : Nat) : Bool :=
  let col := c a
  let span := atColour ks col - 1
  let m := Nat.div (Nat.sub N a.succ) span
  Nat.ble col.succ ks.length &&
    (Nat.ble N (Nat.add a (Nat.mul span m.succ)) &&
      every (fun j => !(Nat.beq (c (Nat.add a j.succ)) col) ||
                       missing c a j.succ col span) m)

def check (ks : List Nat) (N : Nat) (c : Nat → Nat) : Bool :=
  every (fun i => Nat.ble 2 (atColour ks i)) ks.length && every (row ks N c) N

private theorem andTrue {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x
  · cases h
  · exact ⟨rfl, h⟩

private theorem orTrue {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x
  · exact .inr h
  · exact .inl rfl

private theorem selfBeq (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ n ih => exact ih

private theorem missingSound {c : Nat → Nat} {a d col s : Nat}
    (h : missing c a d col s = true) : ∃ j ≤ s, c (a + j*d) ≠ col := by
  induction s with
  | zero => cases h
  | succ n ih =>
    change (!(Nat.beq (c (a + (n+1)*d)) col) || missing c a d col n) = true at h
    cases orTrue h with
    | inl he =>
      refine ⟨n+1, Nat.le_refl _, ?_⟩
      intro e
      rw [e, selfBeq] at he
      cases he
    | inr he =>
      obtain ⟨j, hj, ne⟩ := ih he
      exact ⟨j, Nat.le.step hj, ne⟩

theorem everySound {p : Nat → Bool} {n : Nat} (h : every p n = true) :
    ∀ a < n, p a = true := by
  induction n with
  | zero => exact fun a lt => False.elim (Nat.not_lt_zero a lt)
  | succ n ih =>
    change (p n && every p n) = true at h
    obtain ⟨pn, prev⟩ := andTrue h
    intro a lt
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
    | inl l => exact ih prev a l
    | inr e => subst a; exact pn

theorem join {p : Nat → Bool} {a b : Nat} (h : every p a = true)
    (g : every (fun i => p (a+i)) b = true) : every p (a+b) = true := by
  induction b with
  | zero => exact h
  | succ n ih =>
    change (p (a+n) && every (fun i => p (a+i)) n) = true at g
    obtain ⟨pn, prev⟩ := andTrue g
    change (p (a+n) && every p (a+n)) = true
    rw [pn, ih prev]
    rfl

theorem checkSound {ks : List Nat} {N : Nat} {c : Nat → Nat}
    (h : check ks N c = true) : Valid ks N c := by
  obtain ⟨lengths, valid⟩ := andTrue h
  have rows := everySound valid
  constructor
  · intro i hi
    exact Nat.le_of_ble_eq_true (andTrue (rows i hi)).1
  · intro col hc a d pos last
    have ha := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) last
    have pk : 2 ≤ atColour ks col := Nat.le_of_ble_eq_true (everySound lengths col hc)
    cases Nat.decEq (c a) col with
    | isFalse ne =>
      refine ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) pk, ?_⟩
      rw [Nat.zero_mul, Nat.add_zero]
      exact ne
    | isTrue e =>
      have ok := (andTrue (rows a ha)).2
      let span := atColour ks col - 1
      let m := Nat.div (Nat.sub N a.succ) span
      have hs : 1 ≤ span := by
        unfold span
        generalize atColour ks col = k at pk ⊢
        cases k with
        | zero => cases pk
        | succ k => exact Nat.le_of_succ_le_succ pk
      rw [e] at ok
      obtain ⟨bound, scan⟩ := andTrue ok
      have upper : N ≤ a + span*m.succ := Nat.le_of_ble_eq_true bound
      have le : d ≤ m := by
        apply Nat.le_of_not_gt
        intro over
        have big := Nat.add_le_add_left (Nat.mul_le_mul_left span over) a
        exact Nat.not_lt_of_ge (Nat.le_trans upper big) last
      have found : ∃ j ≤ span, c (a+j*d) ≠ col := by
        cases d with
        | zero => cases pos
        | succ t =>
          have hit := everySound scan t le
          cases orTrue hit with
          | inr hmiss => exact missingSound hmiss
          | inl first =>
            refine ⟨1, hs, ?_⟩
            rw [Nat.one_mul]
            intro eq
            change (!Nat.beq (c (a + t.succ)) col) = true at first
            rw [eq, selfBeq] at first
            cases first
      obtain ⟨j, hj, miss⟩ := found
      unfold span at hj
      refine ⟨j, ?_, miss⟩
      generalize atColour ks col = k at pk hj ⊢
      cases k with
      | zero => cases pk
      | succ k => exact Nat.succ_le_succ hj

theorem lower {ks : List Nat} {N : Nat} {c : Nat → Nat}
    (h : check ks N c = true) : WGe ks (N+1) := by
  intro n force
  apply Nat.lt_of_not_le
  intro le
  obtain ⟨range, free⟩ := checkSound h
  apply force c
  constructor
  · exact fun i hi => range i (Nat.lt_of_lt_of_le hi le)
  · intro col hc a d hd endpt
    exact free col hc a d hd (Nat.lt_of_lt_of_le endpt le)

#print axioms checkSound
#print axioms join
#print axioms lower

-- Concrete colourings, with one digit per position in base eight.
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certify {ks : List Nat} {N : Nat} {c : Nat → Nat}
    (size : every (fun i => Nat.ble 2 (atColour ks i)) ks.length = true)
    (scan : every (row ks N c) N = true) : WGe ks (N+1) := by
  apply lower (c := c)
  unfold check
  rw [size, scan]
  rfl

def c445 : Nat → Nat := digit 20461578335892452787895108154646727588490414654112237021605066644908766080037095962642145961570096386130608193880731801130719356477751393074602140185455768844513465331438681384706027200458748490350581615057932601265924784821912285037396529964274618446142429004816174377633055056010
private def test445 := row [4, 4, 5] 312 c445
private theorem part445_0 : every (fun j => test445 (0+j)) 48 = true := by decide +kernel
private theorem part445_48 : every (fun j => test445 (48+j)) 48 = true := by decide +kernel
private theorem part445_96 : every (fun j => test445 (96+j)) 48 = true := by decide +kernel
private theorem part445_144 : every (fun j => test445 (144+j)) 48 = true := by decide +kernel
private theorem part445_192 : every (fun j => test445 (192+j)) 48 = true := by decide +kernel
private theorem part445_240 : every (fun j => test445 (240+j)) 48 = true := by decide +kernel
private theorem part445_288 : every (fun j => test445 (288+j)) 24 = true := by decide +kernel

theorem W445 : WGe [4, 4, 5] 313 := by
  apply certify (N := 312) (c := c445) (by rfl)
  have t0 : every test445 0 = true := rfl
  have t48 := join (p := test445) (a := 0) (b := 48) t0 part445_0
  have t96 := join (p := test445) (a := 48) (b := 48) t48 part445_48
  have t144 := join (p := test445) (a := 96) (b := 48) t96 part445_96
  have t192 := join (p := test445) (a := 144) (b := 48) t144 part445_144
  have t240 := join (p := test445) (a := 192) (b := 48) t192 part445_192
  have t288 := join (p := test445) (a := 240) (b := 48) t240 part445_240
  have t312 := join (p := test445) (a := 288) (b := 24) t288 part445_288
  exact t312
#print axioms W445

def c455 : Nat → Nat := digit 659727456932456842158472012392447508114815223173860802370474619349507345574616567313988616006629617412091044469285669437806012813908990898483316670105292727398544145124295646109749414031525419761242174641826432134564651218633325405163216549893623612454442697811122216167253502671106289728156991090060636654224909885816919420223047208877038507716257622088487776977199689
private def test455 := row [4, 5, 5] 409 c455
private theorem part455_0 : every (fun j => test455 (0+j)) 48 = true := by decide +kernel
private theorem part455_48 : every (fun j => test455 (48+j)) 48 = true := by decide +kernel
private theorem part455_96 : every (fun j => test455 (96+j)) 48 = true := by decide +kernel
private theorem part455_144 : every (fun j => test455 (144+j)) 48 = true := by decide +kernel
private theorem part455_192 : every (fun j => test455 (192+j)) 48 = true := by decide +kernel
private theorem part455_240 : every (fun j => test455 (240+j)) 48 = true := by decide +kernel
private theorem part455_288 : every (fun j => test455 (288+j)) 48 = true := by decide +kernel
private theorem part455_336 : every (fun j => test455 (336+j)) 48 = true := by decide +kernel
private theorem part455_384 : every (fun j => test455 (384+j)) 25 = true := by decide +kernel

theorem W455 : WGe [4, 5, 5] 410 := by
  apply certify (N := 409) (c := c455) (by rfl)
  have t0 : every test455 0 = true := rfl
  have t48 := join (p := test455) (a := 0) (b := 48) t0 part455_0
  have t96 := join (p := test455) (a := 48) (b := 48) t48 part455_48
  have t144 := join (p := test455) (a := 96) (b := 48) t96 part455_96
  have t192 := join (p := test455) (a := 144) (b := 48) t144 part455_144
  have t240 := join (p := test455) (a := 192) (b := 48) t192 part455_192
  have t288 := join (p := test455) (a := 240) (b := 48) t240 part455_240
  have t336 := join (p := test455) (a := 288) (b := 48) t288 part455_288
  have t384 := join (p := test455) (a := 336) (b := 48) t336 part455_336
  have t409 := join (p := test455) (a := 384) (b := 25) t384 part455_384
  exact t409
#print axioms W455

def c3344 : Nat → Nat := digit 9549456581614502766839151929096706765491842180391571071400980338469939876147628211473919042818102225578626019629993718709957156040328774357021417662387537400005396444410664540779667
private def test3344 := row [3, 3, 4, 4] 201 c3344
private theorem part3344_0 : every (fun j => test3344 (0+j)) 48 = true := by decide +kernel
private theorem part3344_48 : every (fun j => test3344 (48+j)) 48 = true := by decide +kernel
private theorem part3344_96 : every (fun j => test3344 (96+j)) 48 = true := by decide +kernel
private theorem part3344_144 : every (fun j => test3344 (144+j)) 48 = true := by decide +kernel
private theorem part3344_192 : every (fun j => test3344 (192+j)) 9 = true := by decide +kernel

theorem W3344 : WGe [3, 3, 4, 4] 202 := by
  apply certify (N := 201) (c := c3344) (by rfl)
  have t0 : every test3344 0 = true := rfl
  have t48 := join (p := test3344) (a := 0) (b := 48) t0 part3344_0
  have t96 := join (p := test3344) (a := 48) (b := 48) t48 part3344_48
  have t144 := join (p := test3344) (a := 96) (b := 48) t96 part3344_96
  have t192 := join (p := test3344) (a := 144) (b := 48) t144 part3344_144
  have t201 := join (p := test3344) (a := 192) (b := 9) t192 part3344_192
  exact t201
#print axioms W3344

def c3444 : Nat → Nat := digit 2991566365534270336374964941742877705844918665750698555812026516721275327389108189123325414501154747076211513189458977368476648434502782551033817079977734993452454202218025715581778302021069409532578798750750470911471954156067220585439708377932626847566804912362953826598294136263176207245024964617
private def test3444 := row [3, 4, 4, 4] 330 c3444
private theorem part3444_0 : every (fun j => test3444 (0+j)) 48 = true := by decide +kernel
private theorem part3444_48 : every (fun j => test3444 (48+j)) 48 = true := by decide +kernel
private theorem part3444_96 : every (fun j => test3444 (96+j)) 48 = true := by decide +kernel
private theorem part3444_144 : every (fun j => test3444 (144+j)) 48 = true := by decide +kernel
private theorem part3444_192 : every (fun j => test3444 (192+j)) 48 = true := by decide +kernel
private theorem part3444_240 : every (fun j => test3444 (240+j)) 48 = true := by decide +kernel
private theorem part3444_288 : every (fun j => test3444 (288+j)) 42 = true := by decide +kernel

theorem W3444 : WGe [3, 4, 4, 4] 331 := by
  apply certify (N := 330) (c := c3444) (by rfl)
  have t0 : every test3444 0 = true := rfl
  have t48 := join (p := test3444) (a := 0) (b := 48) t0 part3444_0
  have t96 := join (p := test3444) (a := 48) (b := 48) t48 part3444_48
  have t144 := join (p := test3444) (a := 96) (b := 48) t96 part3444_96
  have t192 := join (p := test3444) (a := 144) (b := 48) t144 part3444_144
  have t240 := join (p := test3444) (a := 192) (b := 48) t192 part3444_192
  have t288 := join (p := test3444) (a := 240) (b := 48) t240 part3444_240
  have t330 := join (p := test3444) (a := 288) (b := 42) t288 part3444_288
  exact t330
#print axioms W3444

def c33334 : Nat → Nat := digit 4628398405034552558020292155551109629296610650059188099836966363681144548139139015922893086938675266487191171795681559613557744253900742070238834008943038273205143333964421121828
private def test33334 := row [3, 3, 3, 3, 4] 197 c33334
private theorem part33334_0 : every (fun j => test33334 (0+j)) 48 = true := by decide +kernel
private theorem part33334_48 : every (fun j => test33334 (48+j)) 48 = true := by decide +kernel
private theorem part33334_96 : every (fun j => test33334 (96+j)) 48 = true := by decide +kernel
private theorem part33334_144 : every (fun j => test33334 (144+j)) 48 = true := by decide +kernel
private theorem part33334_192 : every (fun j => test33334 (192+j)) 5 = true := by decide +kernel

theorem W33334 : WGe [3, 3, 3, 3, 4] 198 := by
  apply certify (N := 197) (c := c33334) (by rfl)
  have t0 : every test33334 0 = true := rfl
  have t48 := join (p := test33334) (a := 0) (b := 48) t0 part33334_0
  have t96 := join (p := test33334) (a := 48) (b := 48) t48 part33334_48
  have t144 := join (p := test33334) (a := 96) (b := 48) t96 part33334_96
  have t192 := join (p := test33334) (a := 144) (b := 48) t144 part33334_144
  have t197 := join (p := test33334) (a := 192) (b := 5) t192 part33334_192
  exact t197
#print axioms W33334

def c33344 : Nat → Nat := digit 286506381099305332740767672435797457401648194587823099220742310306686470129621859492273987623756346790822387999037471206295070739138664714544788853179267774850760129914353006982454142681089494838497407131137033270033725238610300393830631376993267064607115226086164229525773338312
private def test33344 := row [3, 3, 3, 4, 4] 311 c33344
private theorem part33344_0 : every (fun j => test33344 (0+j)) 48 = true := by decide +kernel
private theorem part33344_48 : every (fun j => test33344 (48+j)) 48 = true := by decide +kernel
private theorem part33344_96 : every (fun j => test33344 (96+j)) 48 = true := by decide +kernel
private theorem part33344_144 : every (fun j => test33344 (144+j)) 48 = true := by decide +kernel
private theorem part33344_192 : every (fun j => test33344 (192+j)) 48 = true := by decide +kernel
private theorem part33344_240 : every (fun j => test33344 (240+j)) 48 = true := by decide +kernel
private theorem part33344_288 : every (fun j => test33344 (288+j)) 23 = true := by decide +kernel

theorem W33344 : WGe [3, 3, 3, 4, 4] 312 := by
  apply certify (N := 311) (c := c33344) (by rfl)
  have t0 : every test33344 0 = true := rfl
  have t48 := join (p := test33344) (a := 0) (b := 48) t0 part33344_0
  have t96 := join (p := test33344) (a := 48) (b := 48) t48 part33344_48
  have t144 := join (p := test33344) (a := 96) (b := 48) t96 part33344_96
  have t192 := join (p := test33344) (a := 144) (b := 48) t144 part33344_144
  have t240 := join (p := test33344) (a := 192) (b := 48) t192 part33344_192
  have t288 := join (p := test33344) (a := 240) (b := 48) t240 part33344_240
  have t311 := join (p := test33344) (a := 288) (b := 23) t288 part33344_288
  exact t311
#print axioms W33344

def c33444 : Nat → Nat := digit 17850923696881600338648394216640810602405776803496571086497039132596057917109292423076739397536763317706753414867629501847312974620967220390928327023762467524826737716899308065355958001652975853907158308354982244429286863814738980733163671264424879388450353889108593186598656504369602684829134819075950992784414131096361241807734502673712652491982269529716602484648422459154426802325202
private def test33444 := row [3, 3, 4, 4, 4] 427 c33444
private theorem part33444_0 : every (fun j => test33444 (0+j)) 48 = true := by decide +kernel
private theorem part33444_48 : every (fun j => test33444 (48+j)) 48 = true := by decide +kernel
private theorem part33444_96 : every (fun j => test33444 (96+j)) 48 = true := by decide +kernel
private theorem part33444_144 : every (fun j => test33444 (144+j)) 48 = true := by decide +kernel
private theorem part33444_192 : every (fun j => test33444 (192+j)) 48 = true := by decide +kernel
private theorem part33444_240 : every (fun j => test33444 (240+j)) 48 = true := by decide +kernel
private theorem part33444_288 : every (fun j => test33444 (288+j)) 48 = true := by decide +kernel
private theorem part33444_336 : every (fun j => test33444 (336+j)) 48 = true := by decide +kernel
private theorem part33444_384 : every (fun j => test33444 (384+j)) 43 = true := by decide +kernel

theorem W33444 : WGe [3, 3, 4, 4, 4] 428 := by
  apply certify (N := 427) (c := c33444) (by rfl)
  have t0 : every test33444 0 = true := rfl
  have t48 := join (p := test33444) (a := 0) (b := 48) t0 part33444_0
  have t96 := join (p := test33444) (a := 48) (b := 48) t48 part33444_48
  have t144 := join (p := test33444) (a := 96) (b := 48) t96 part33444_96
  have t192 := join (p := test33444) (a := 144) (b := 48) t144 part33444_144
  have t240 := join (p := test33444) (a := 192) (b := 48) t192 part33444_192
  have t288 := join (p := test33444) (a := 240) (b := 48) t240 part33444_240
  have t336 := join (p := test33444) (a := 288) (b := 48) t288 part33444_288
  have t384 := join (p := test33444) (a := 336) (b := 48) t336 part33444_336
  have t427 := join (p := test33444) (a := 384) (b := 43) t384 part33444_384
  exact t427
#print axioms W33444

def c34444 : Nat → Nat := digit 172786370449432614995972840067192651781137776872988669103239017258103549947230815566727987723833605807391337585934619565580945411894501626169353519924620719631947840625335798419464795505165202033283029791219270151432295845524073239644718916566828688631078757515186259161987407030202814489041044522834877413441925006871597536323487447263778985668879629003454023894400073720113827520215108797380489654291000253548170516255253231175236956288555744839595723229910067646064473910781377880982106114691911770227015740466161840456801437875216295264969421694315529031954733635420517339888668622718674436758426348907000298067128574620008648793482060422289269735563788408242668452000258962215697304067522530674156968152642195784117477098876077291465661727724550520680507425194802921949374774785655992034190039304865289350294645666480063198999507327642980861299230080707033173702665395887730206734547337298879038537553315107896454855765734124724283653526945204722421980923634886042787286888457
private def test34444 := row [3, 4, 4, 4, 4] 1086 c34444
private theorem part34444_0 : every (fun j => test34444 (0+j)) 16 = true := by decide +kernel
private theorem part34444_16 : every (fun j => test34444 (16+j)) 16 = true := by decide +kernel
private theorem part34444_32 : every (fun j => test34444 (32+j)) 16 = true := by decide +kernel
private theorem part34444_48 : every (fun j => test34444 (48+j)) 16 = true := by decide +kernel
private theorem part34444_64 : every (fun j => test34444 (64+j)) 16 = true := by decide +kernel
private theorem part34444_80 : every (fun j => test34444 (80+j)) 16 = true := by decide +kernel
private theorem part34444_96 : every (fun j => test34444 (96+j)) 16 = true := by decide +kernel
private theorem part34444_112 : every (fun j => test34444 (112+j)) 16 = true := by decide +kernel
private theorem part34444_128 : every (fun j => test34444 (128+j)) 16 = true := by decide +kernel
private theorem part34444_144 : every (fun j => test34444 (144+j)) 16 = true := by decide +kernel
private theorem part34444_160 : every (fun j => test34444 (160+j)) 16 = true := by decide +kernel
private theorem part34444_176 : every (fun j => test34444 (176+j)) 16 = true := by decide +kernel
private theorem part34444_192 : every (fun j => test34444 (192+j)) 16 = true := by decide +kernel
private theorem part34444_208 : every (fun j => test34444 (208+j)) 16 = true := by decide +kernel
private theorem part34444_224 : every (fun j => test34444 (224+j)) 16 = true := by decide +kernel
private theorem part34444_240 : every (fun j => test34444 (240+j)) 16 = true := by decide +kernel
private theorem part34444_256 : every (fun j => test34444 (256+j)) 16 = true := by decide +kernel
private theorem part34444_272 : every (fun j => test34444 (272+j)) 16 = true := by decide +kernel
private theorem part34444_288 : every (fun j => test34444 (288+j)) 16 = true := by decide +kernel
private theorem part34444_304 : every (fun j => test34444 (304+j)) 16 = true := by decide +kernel
private theorem part34444_320 : every (fun j => test34444 (320+j)) 16 = true := by decide +kernel
private theorem part34444_336 : every (fun j => test34444 (336+j)) 16 = true := by decide +kernel
private theorem part34444_352 : every (fun j => test34444 (352+j)) 16 = true := by decide +kernel
private theorem part34444_368 : every (fun j => test34444 (368+j)) 16 = true := by decide +kernel
private theorem part34444_384 : every (fun j => test34444 (384+j)) 16 = true := by decide +kernel
private theorem part34444_400 : every (fun j => test34444 (400+j)) 16 = true := by decide +kernel
private theorem part34444_416 : every (fun j => test34444 (416+j)) 16 = true := by decide +kernel
private theorem part34444_432 : every (fun j => test34444 (432+j)) 16 = true := by decide +kernel
private theorem part34444_448 : every (fun j => test34444 (448+j)) 16 = true := by decide +kernel
private theorem part34444_464 : every (fun j => test34444 (464+j)) 16 = true := by decide +kernel
private theorem part34444_480 : every (fun j => test34444 (480+j)) 16 = true := by decide +kernel
private theorem part34444_496 : every (fun j => test34444 (496+j)) 16 = true := by decide +kernel
private theorem part34444_512 : every (fun j => test34444 (512+j)) 16 = true := by decide +kernel
private theorem part34444_528 : every (fun j => test34444 (528+j)) 16 = true := by decide +kernel
private theorem part34444_544 : every (fun j => test34444 (544+j)) 16 = true := by decide +kernel
private theorem part34444_560 : every (fun j => test34444 (560+j)) 16 = true := by decide +kernel
private theorem part34444_576 : every (fun j => test34444 (576+j)) 16 = true := by decide +kernel
private theorem part34444_592 : every (fun j => test34444 (592+j)) 16 = true := by decide +kernel
private theorem part34444_608 : every (fun j => test34444 (608+j)) 16 = true := by decide +kernel
private theorem part34444_624 : every (fun j => test34444 (624+j)) 16 = true := by decide +kernel
private theorem part34444_640 : every (fun j => test34444 (640+j)) 16 = true := by decide +kernel
private theorem part34444_656 : every (fun j => test34444 (656+j)) 16 = true := by decide +kernel
private theorem part34444_672 : every (fun j => test34444 (672+j)) 16 = true := by decide +kernel
private theorem part34444_688 : every (fun j => test34444 (688+j)) 16 = true := by decide +kernel
private theorem part34444_704 : every (fun j => test34444 (704+j)) 16 = true := by decide +kernel
private theorem part34444_720 : every (fun j => test34444 (720+j)) 16 = true := by decide +kernel
private theorem part34444_736 : every (fun j => test34444 (736+j)) 16 = true := by decide +kernel
private theorem part34444_752 : every (fun j => test34444 (752+j)) 16 = true := by decide +kernel
private theorem part34444_768 : every (fun j => test34444 (768+j)) 16 = true := by decide +kernel
private theorem part34444_784 : every (fun j => test34444 (784+j)) 16 = true := by decide +kernel
private theorem part34444_800 : every (fun j => test34444 (800+j)) 16 = true := by decide +kernel
private theorem part34444_816 : every (fun j => test34444 (816+j)) 16 = true := by decide +kernel
private theorem part34444_832 : every (fun j => test34444 (832+j)) 16 = true := by decide +kernel
private theorem part34444_848 : every (fun j => test34444 (848+j)) 16 = true := by decide +kernel
private theorem part34444_864 : every (fun j => test34444 (864+j)) 16 = true := by decide +kernel
private theorem part34444_880 : every (fun j => test34444 (880+j)) 16 = true := by decide +kernel
private theorem part34444_896 : every (fun j => test34444 (896+j)) 16 = true := by decide +kernel
private theorem part34444_912 : every (fun j => test34444 (912+j)) 16 = true := by decide +kernel
private theorem part34444_928 : every (fun j => test34444 (928+j)) 16 = true := by decide +kernel
private theorem part34444_944 : every (fun j => test34444 (944+j)) 16 = true := by decide +kernel
private theorem part34444_960 : every (fun j => test34444 (960+j)) 16 = true := by decide +kernel
private theorem part34444_976 : every (fun j => test34444 (976+j)) 16 = true := by decide +kernel
private theorem part34444_992 : every (fun j => test34444 (992+j)) 16 = true := by decide +kernel
private theorem part34444_1008 : every (fun j => test34444 (1008+j)) 16 = true := by decide +kernel
private theorem part34444_1024 : every (fun j => test34444 (1024+j)) 16 = true := by decide +kernel
private theorem part34444_1040 : every (fun j => test34444 (1040+j)) 16 = true := by decide +kernel
private theorem part34444_1056 : every (fun j => test34444 (1056+j)) 16 = true := by decide +kernel
private theorem part34444_1072 : every (fun j => test34444 (1072+j)) 14 = true := by decide +kernel

theorem W34444 : WGe [3, 4, 4, 4, 4] 1087 := by
  apply certify (N := 1086) (c := c34444) (by rfl)
  have t0 : every test34444 0 = true := rfl
  have t16 := join (p := test34444) (a := 0) (b := 16) t0 part34444_0
  have t32 := join (p := test34444) (a := 16) (b := 16) t16 part34444_16
  have t48 := join (p := test34444) (a := 32) (b := 16) t32 part34444_32
  have t64 := join (p := test34444) (a := 48) (b := 16) t48 part34444_48
  have t80 := join (p := test34444) (a := 64) (b := 16) t64 part34444_64
  have t96 := join (p := test34444) (a := 80) (b := 16) t80 part34444_80
  have t112 := join (p := test34444) (a := 96) (b := 16) t96 part34444_96
  have t128 := join (p := test34444) (a := 112) (b := 16) t112 part34444_112
  have t144 := join (p := test34444) (a := 128) (b := 16) t128 part34444_128
  have t160 := join (p := test34444) (a := 144) (b := 16) t144 part34444_144
  have t176 := join (p := test34444) (a := 160) (b := 16) t160 part34444_160
  have t192 := join (p := test34444) (a := 176) (b := 16) t176 part34444_176
  have t208 := join (p := test34444) (a := 192) (b := 16) t192 part34444_192
  have t224 := join (p := test34444) (a := 208) (b := 16) t208 part34444_208
  have t240 := join (p := test34444) (a := 224) (b := 16) t224 part34444_224
  have t256 := join (p := test34444) (a := 240) (b := 16) t240 part34444_240
  have t272 := join (p := test34444) (a := 256) (b := 16) t256 part34444_256
  have t288 := join (p := test34444) (a := 272) (b := 16) t272 part34444_272
  have t304 := join (p := test34444) (a := 288) (b := 16) t288 part34444_288
  have t320 := join (p := test34444) (a := 304) (b := 16) t304 part34444_304
  have t336 := join (p := test34444) (a := 320) (b := 16) t320 part34444_320
  have t352 := join (p := test34444) (a := 336) (b := 16) t336 part34444_336
  have t368 := join (p := test34444) (a := 352) (b := 16) t352 part34444_352
  have t384 := join (p := test34444) (a := 368) (b := 16) t368 part34444_368
  have t400 := join (p := test34444) (a := 384) (b := 16) t384 part34444_384
  have t416 := join (p := test34444) (a := 400) (b := 16) t400 part34444_400
  have t432 := join (p := test34444) (a := 416) (b := 16) t416 part34444_416
  have t448 := join (p := test34444) (a := 432) (b := 16) t432 part34444_432
  have t464 := join (p := test34444) (a := 448) (b := 16) t448 part34444_448
  have t480 := join (p := test34444) (a := 464) (b := 16) t464 part34444_464
  have t496 := join (p := test34444) (a := 480) (b := 16) t480 part34444_480
  have t512 := join (p := test34444) (a := 496) (b := 16) t496 part34444_496
  have t528 := join (p := test34444) (a := 512) (b := 16) t512 part34444_512
  have t544 := join (p := test34444) (a := 528) (b := 16) t528 part34444_528
  have t560 := join (p := test34444) (a := 544) (b := 16) t544 part34444_544
  have t576 := join (p := test34444) (a := 560) (b := 16) t560 part34444_560
  have t592 := join (p := test34444) (a := 576) (b := 16) t576 part34444_576
  have t608 := join (p := test34444) (a := 592) (b := 16) t592 part34444_592
  have t624 := join (p := test34444) (a := 608) (b := 16) t608 part34444_608
  have t640 := join (p := test34444) (a := 624) (b := 16) t624 part34444_624
  have t656 := join (p := test34444) (a := 640) (b := 16) t640 part34444_640
  have t672 := join (p := test34444) (a := 656) (b := 16) t656 part34444_656
  have t688 := join (p := test34444) (a := 672) (b := 16) t672 part34444_672
  have t704 := join (p := test34444) (a := 688) (b := 16) t688 part34444_688
  have t720 := join (p := test34444) (a := 704) (b := 16) t704 part34444_704
  have t736 := join (p := test34444) (a := 720) (b := 16) t720 part34444_720
  have t752 := join (p := test34444) (a := 736) (b := 16) t736 part34444_736
  have t768 := join (p := test34444) (a := 752) (b := 16) t752 part34444_752
  have t784 := join (p := test34444) (a := 768) (b := 16) t768 part34444_768
  have t800 := join (p := test34444) (a := 784) (b := 16) t784 part34444_784
  have t816 := join (p := test34444) (a := 800) (b := 16) t800 part34444_800
  have t832 := join (p := test34444) (a := 816) (b := 16) t816 part34444_816
  have t848 := join (p := test34444) (a := 832) (b := 16) t832 part34444_832
  have t864 := join (p := test34444) (a := 848) (b := 16) t848 part34444_848
  have t880 := join (p := test34444) (a := 864) (b := 16) t864 part34444_864
  have t896 := join (p := test34444) (a := 880) (b := 16) t880 part34444_880
  have t912 := join (p := test34444) (a := 896) (b := 16) t896 part34444_896
  have t928 := join (p := test34444) (a := 912) (b := 16) t912 part34444_912
  have t944 := join (p := test34444) (a := 928) (b := 16) t928 part34444_928
  have t960 := join (p := test34444) (a := 944) (b := 16) t944 part34444_944
  have t976 := join (p := test34444) (a := 960) (b := 16) t960 part34444_960
  have t992 := join (p := test34444) (a := 976) (b := 16) t976 part34444_976
  have t1008 := join (p := test34444) (a := 992) (b := 16) t992 part34444_992
  have t1024 := join (p := test34444) (a := 1008) (b := 16) t1008 part34444_1008
  have t1040 := join (p := test34444) (a := 1024) (b := 16) t1024 part34444_1024
  have t1056 := join (p := test34444) (a := 1040) (b := 16) t1040 part34444_1040
  have t1072 := join (p := test34444) (a := 1056) (b := 16) t1056 part34444_1056
  have t1086 := join (p := test34444) (a := 1072) (b := 14) t1072 part34444_1072
  exact t1086
#print axioms W34444

end Mixed
