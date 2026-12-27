import Three
open Check Three
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem ramsey_J5_J8 : JJ 5 8 66 :=
  ⟨J58.red, simple J58.valid, J58.left, J58.right⟩
theorem ramsey_J6_J7 : JJ 6 7 66 :=
  ⟨J67.red, simple J67.valid, J67.left, J67.right⟩
theorem ramsey_J5_K8 : JK 5 8 70 :=
  ⟨K8.red, simple K8.valid, K8.left, K8.right⟩
theorem ramsey_J5_J9 : JJ 5 9 70 :=
  ⟨K8.red, simple K8.valid, K8.left, weaken K8.valid (d := 7) K8.right⟩
theorem ramsey_J5_K9 : JK 5 9 75 :=
  ⟨K9.red, simple K9.valid, K9.left, K9.right⟩

namespace Data
def square0 : Nat := 1380416797687268483792470865775106779655108532509294045585127720610878412317424592182501936799585160100450647094918508330835277494425648835100589452280104749151934857856355220807435173199232025015097191891037317991112176442095861936504658712102467212728048564460260357721387106321443088421647439037095908643946134600861810593071540302682642995461935596123006130118661405915697220765249018549319350841497409495426003758610718171611772159716743064912768607087227648818873354096975921585690491776092490010983035594586680070863325584389718387490372504202228065018281409711426034588877749191256772208690287813863857936527325600057457232751757052372551794078068328311055077588714297568227976081734493143189361680381538943927685416425164275890236920321139830955517857378155652286660718345484506912928869290032711472280056
def square1 : Nat := 2760833595374537777766311445364636607131271030177137593968513204707032057438846882447751924810295725197814859966729122543983364288781987202655170764460684472542877016075650098966539460216160771371539991032920068886663892346863429577065758514304663596158195172504201473196723077383346056805665344738137862101968612477535687021654224578247715306862123873051345760899488280988496272186412824976284548243361384249764778557310828758063222601225486349290723955566489731546900824503567178496513844315746745715923248377485792094764107205260923422474047845904246930419146102993409594171181869786873098585167761860738433206740182847855652148856507401340722610066535953057932700089790701294721452786854509584443619949558497419236610529951546228291123468976228223552612198816100501876183219686732474374975135349772712654376448
def square2 : Nat := 690208398843634578095442011960909251130697497324831320561568926732776949788750571957006113416449139005884860753613174407138623045850427401018987232741377985509901485594015180510752791505423833919387209530397433942412643263011003527462820534456433613547215201775141701603326697291685289643644386369808349637308028672866229879272479751300668473705775308621633632955456531523083315532198422739116142182533759390176596438589217084195879365883382170871775134307385656056145913062166275314387918812614043282566173591973219617571634539503466947469549761100487249061716992992517677470233839493477709229558207240916038432068908643520045286862798353360992130781927752469371282368283368221088983104728811045515684502614452575943545764800389175793267801967773113502628844689725920925802518804602237545979269773611561092382726

def squareG0 := adj 52 square0
def squareG1 := adj 52 square1
def squareG2 := adj 52 square2
theorem squarePaint : Paint 52 squareG0 squareG1 squareG2 :=
  painted (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sq0 : Complete squareG0 4 52 := assemble (d := 3) (noCut _) (by decide +kernel)
theorem sq1 : Complete squareG1 4 52 := assemble (d := 3) (noCut _) (by decide +kernel)
theorem sq2 : Square 52 squareG2 := squareOK (by decide +kernel)
def pair0 : Nat := 190718926169665924727632877277506799563335295857450660141117329438371667698667571312036079383677365628479056
def pair1 : Nat := 1203527984974427490678016528948831015939036689762477563338370846037204713606288972761816853759967897596991874
def pair2 : Nat := 954293431882861645606661804033092634530700472753571621650356540623333612067501729293817203501144530554667052

def pairG0 := adj 19 pair0
def pairG1 := adj 19 pair1
def pairG2 := adj 19 pair2
theorem pairPaint : Paint 19 pairG0 pairG1 pairG2 :=
  painted (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pa0 : Pair 19 pairG0 := pairOK (by decide +kernel)
theorem pa1 : Pair 19 pairG1 := pairOK (by decide +kernel)
theorem pa2 : Pair 19 pairG2 := pairOK (by decide +kernel)
def triple0 : Nat := 7956582640150925598406610906458344744322567107754428478318133977986281500855410104102346469187821079333248926069262815986860978995395474173834784371256448638711168101691436355953082300481413795011487918255077865743221623933589895436895256508907882568732529326718737509353711621838773256470
def triple1 : Nat := 339093440098529271097225236708152740019865993765063980759010369926035432044043455156407040204599160086105515116203241144485646065203544677029047403892797403583413764527353898034560427523208217293820979443137655620495994646373779402403086540893873658951858380964250650893346067943364242976
def triple2 : Nat := 1449637928881536476437915741162939755133565943426658365007648710327029921112369574625601125153612858219203105127889506009456179668426904406523525829400414034975947974065964903126569154785351121117736463891607389254320091141037877031005399541996209903069538094983124512961318611888724660424

def tripleG0 := adj 31 triple0
def tripleG1 := adj 31 triple1
def tripleG2 := adj 31 triple2
theorem triplePaint : Paint 31 tripleG0 tripleG1 tripleG2 :=
  painted (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem t0_0 : tripRow 31 tripleG0 0 = true := by decide +kernel
private theorem t0_1 : tripRow 31 tripleG0 1 = true := by decide +kernel
private theorem t0_2 : tripRow 31 tripleG0 2 = true := by decide +kernel
private theorem t0_3 : tripRow 31 tripleG0 3 = true := by decide +kernel
private theorem t0_4 : tripRow 31 tripleG0 4 = true := by decide +kernel
private theorem t0_5 : tripRow 31 tripleG0 5 = true := by decide +kernel
private theorem t0_6 : tripRow 31 tripleG0 6 = true := by decide +kernel
private theorem t0_7 : tripRow 31 tripleG0 7 = true := by decide +kernel
private theorem t0_8 : tripRow 31 tripleG0 8 = true := by decide +kernel
private theorem t0_9 : tripRow 31 tripleG0 9 = true := by decide +kernel
private theorem t0_10 : tripRow 31 tripleG0 10 = true := by decide +kernel
private theorem t0_11 : tripRow 31 tripleG0 11 = true := by decide +kernel
private theorem t0_12 : tripRow 31 tripleG0 12 = true := by decide +kernel
private theorem t0_13 : tripRow 31 tripleG0 13 = true := by decide +kernel
private theorem t0_14 : tripRow 31 tripleG0 14 = true := by decide +kernel
private theorem t0_15 : tripRow 31 tripleG0 15 = true := by decide +kernel
private theorem t0_16 : tripRow 31 tripleG0 16 = true := by decide +kernel
private theorem t0_17 : tripRow 31 tripleG0 17 = true := by decide +kernel
private theorem t0_18 : tripRow 31 tripleG0 18 = true := by decide +kernel
private theorem t0_19 : tripRow 31 tripleG0 19 = true := by decide +kernel
private theorem t0_20 : tripRow 31 tripleG0 20 = true := by decide +kernel
private theorem t0_21 : tripRow 31 tripleG0 21 = true := by decide +kernel
private theorem t0_22 : tripRow 31 tripleG0 22 = true := by decide +kernel
private theorem t0_23 : tripRow 31 tripleG0 23 = true := by decide +kernel
private theorem t0_24 : tripRow 31 tripleG0 24 = true := by decide +kernel
private theorem t0_25 : tripRow 31 tripleG0 25 = true := by decide +kernel
private theorem t0_26 : tripRow 31 tripleG0 26 = true := by decide +kernel
private theorem t0_27 : tripRow 31 tripleG0 27 = true := by decide +kernel
private theorem t0_28 : tripRow 31 tripleG0 28 = true := by decide +kernel
private theorem t0_29 : tripRow 31 tripleG0 29 = true := by decide +kernel
private theorem t0_30 : tripRow 31 tripleG0 30 = true := by decide +kernel
theorem tr0 : Triple 31 tripleG0 := tripOK (
  join t0_30 (
  join t0_29 (
  join t0_28 (
  join t0_27 (
  join t0_26 (
  join t0_25 (
  join t0_24 (
  join t0_23 (
  join t0_22 (
  join t0_21 (
  join t0_20 (
  join t0_19 (
  join t0_18 (
  join t0_17 (
  join t0_16 (
  join t0_15 (
  join t0_14 (
  join t0_13 (
  join t0_12 (
  join t0_11 (
  join t0_10 (
  join t0_9 (
  join t0_8 (
  join t0_7 (
  join t0_6 (
  join t0_5 (
  join t0_4 (
  join t0_3 (
  join t0_2 (
  join t0_1 (
  join t0_0 (
  rfl))))))))))))))))))))))))))))))))
private theorem t1_0 : tripRow 31 tripleG1 0 = true := by decide +kernel
private theorem t1_1 : tripRow 31 tripleG1 1 = true := by decide +kernel
private theorem t1_2 : tripRow 31 tripleG1 2 = true := by decide +kernel
private theorem t1_3 : tripRow 31 tripleG1 3 = true := by decide +kernel
private theorem t1_4 : tripRow 31 tripleG1 4 = true := by decide +kernel
private theorem t1_5 : tripRow 31 tripleG1 5 = true := by decide +kernel
private theorem t1_6 : tripRow 31 tripleG1 6 = true := by decide +kernel
private theorem t1_7 : tripRow 31 tripleG1 7 = true := by decide +kernel
private theorem t1_8 : tripRow 31 tripleG1 8 = true := by decide +kernel
private theorem t1_9 : tripRow 31 tripleG1 9 = true := by decide +kernel
private theorem t1_10 : tripRow 31 tripleG1 10 = true := by decide +kernel
private theorem t1_11 : tripRow 31 tripleG1 11 = true := by decide +kernel
private theorem t1_12 : tripRow 31 tripleG1 12 = true := by decide +kernel
private theorem t1_13 : tripRow 31 tripleG1 13 = true := by decide +kernel
private theorem t1_14 : tripRow 31 tripleG1 14 = true := by decide +kernel
private theorem t1_15 : tripRow 31 tripleG1 15 = true := by decide +kernel
private theorem t1_16 : tripRow 31 tripleG1 16 = true := by decide +kernel
private theorem t1_17 : tripRow 31 tripleG1 17 = true := by decide +kernel
private theorem t1_18 : tripRow 31 tripleG1 18 = true := by decide +kernel
private theorem t1_19 : tripRow 31 tripleG1 19 = true := by decide +kernel
private theorem t1_20 : tripRow 31 tripleG1 20 = true := by decide +kernel
private theorem t1_21 : tripRow 31 tripleG1 21 = true := by decide +kernel
private theorem t1_22 : tripRow 31 tripleG1 22 = true := by decide +kernel
private theorem t1_23 : tripRow 31 tripleG1 23 = true := by decide +kernel
private theorem t1_24 : tripRow 31 tripleG1 24 = true := by decide +kernel
private theorem t1_25 : tripRow 31 tripleG1 25 = true := by decide +kernel
private theorem t1_26 : tripRow 31 tripleG1 26 = true := by decide +kernel
private theorem t1_27 : tripRow 31 tripleG1 27 = true := by decide +kernel
private theorem t1_28 : tripRow 31 tripleG1 28 = true := by decide +kernel
private theorem t1_29 : tripRow 31 tripleG1 29 = true := by decide +kernel
private theorem t1_30 : tripRow 31 tripleG1 30 = true := by decide +kernel
theorem tr1 : Triple 31 tripleG1 := tripOK (
  join t1_30 (
  join t1_29 (
  join t1_28 (
  join t1_27 (
  join t1_26 (
  join t1_25 (
  join t1_24 (
  join t1_23 (
  join t1_22 (
  join t1_21 (
  join t1_20 (
  join t1_19 (
  join t1_18 (
  join t1_17 (
  join t1_16 (
  join t1_15 (
  join t1_14 (
  join t1_13 (
  join t1_12 (
  join t1_11 (
  join t1_10 (
  join t1_9 (
  join t1_8 (
  join t1_7 (
  join t1_6 (
  join t1_5 (
  join t1_4 (
  join t1_3 (
  join t1_2 (
  join t1_1 (
  join t1_0 (
  rfl))))))))))))))))))))))))))))))))
private theorem t2_0 : tripRow 31 tripleG2 0 = true := by decide +kernel
private theorem t2_1 : tripRow 31 tripleG2 1 = true := by decide +kernel
private theorem t2_2 : tripRow 31 tripleG2 2 = true := by decide +kernel
private theorem t2_3 : tripRow 31 tripleG2 3 = true := by decide +kernel
private theorem t2_4 : tripRow 31 tripleG2 4 = true := by decide +kernel
private theorem t2_5 : tripRow 31 tripleG2 5 = true := by decide +kernel
private theorem t2_6 : tripRow 31 tripleG2 6 = true := by decide +kernel
private theorem t2_7 : tripRow 31 tripleG2 7 = true := by decide +kernel
private theorem t2_8 : tripRow 31 tripleG2 8 = true := by decide +kernel
private theorem t2_9 : tripRow 31 tripleG2 9 = true := by decide +kernel
private theorem t2_10 : tripRow 31 tripleG2 10 = true := by decide +kernel
private theorem t2_11 : tripRow 31 tripleG2 11 = true := by decide +kernel
private theorem t2_12 : tripRow 31 tripleG2 12 = true := by decide +kernel
private theorem t2_13 : tripRow 31 tripleG2 13 = true := by decide +kernel
private theorem t2_14 : tripRow 31 tripleG2 14 = true := by decide +kernel
private theorem t2_15 : tripRow 31 tripleG2 15 = true := by decide +kernel
private theorem t2_16 : tripRow 31 tripleG2 16 = true := by decide +kernel
private theorem t2_17 : tripRow 31 tripleG2 17 = true := by decide +kernel
private theorem t2_18 : tripRow 31 tripleG2 18 = true := by decide +kernel
private theorem t2_19 : tripRow 31 tripleG2 19 = true := by decide +kernel
private theorem t2_20 : tripRow 31 tripleG2 20 = true := by decide +kernel
private theorem t2_21 : tripRow 31 tripleG2 21 = true := by decide +kernel
private theorem t2_22 : tripRow 31 tripleG2 22 = true := by decide +kernel
private theorem t2_23 : tripRow 31 tripleG2 23 = true := by decide +kernel
private theorem t2_24 : tripRow 31 tripleG2 24 = true := by decide +kernel
private theorem t2_25 : tripRow 31 tripleG2 25 = true := by decide +kernel
private theorem t2_26 : tripRow 31 tripleG2 26 = true := by decide +kernel
private theorem t2_27 : tripRow 31 tripleG2 27 = true := by decide +kernel
private theorem t2_28 : tripRow 31 tripleG2 28 = true := by decide +kernel
private theorem t2_29 : tripRow 31 tripleG2 29 = true := by decide +kernel
private theorem t2_30 : tripRow 31 tripleG2 30 = true := by decide +kernel
theorem tr2 : Triple 31 tripleG2 := tripOK (
  join t2_30 (
  join t2_29 (
  join t2_28 (
  join t2_27 (
  join t2_26 (
  join t2_25 (
  join t2_24 (
  join t2_23 (
  join t2_22 (
  join t2_21 (
  join t2_20 (
  join t2_19 (
  join t2_18 (
  join t2_17 (
  join t2_16 (
  join t2_15 (
  join t2_14 (
  join t2_13 (
  join t2_12 (
  join t2_11 (
  join t2_10 (
  join t2_9 (
  join t2_8 (
  join t2_7 (
  join t2_6 (
  join t2_5 (
  join t2_4 (
  join t2_3 (
  join t2_2 (
  join t2_1 (
  join t2_0 (
  rfl))))))))))))))))))))))))))))))))
end Data
open Data

theorem ramsey_C4_K4_K4 : ∃ a b c, Paint 52 a b c ∧ Complete a 4 52 ∧
    Complete b 4 52 ∧ Square 52 c :=
  ⟨_, _, _, squarePaint, sq0, sq1, sq2⟩

theorem ramsey_three_K23 : ∃ a b c, Paint 19 a b c ∧ Pair 19 a ∧ Pair 19 b ∧ Pair 19 c :=
  ⟨_, _, _, pairPaint, pa0, pa1, pa2⟩

theorem ramsey_three_K33 : ∃ a b c, Paint 31 a b c ∧ Triple 31 a ∧ Triple 31 b ∧ Triple 31 c :=
  ⟨_, _, _, triplePaint, tr0, tr1, tr2⟩

#print axioms ramsey_J5_J8
#print axioms ramsey_J6_J7
#print axioms ramsey_J5_K8
#print axioms ramsey_J5_J9
#print axioms ramsey_J5_K9
#print axioms ramsey_C4_K4_K4
#print axioms ramsey_three_K23
#print axioms ramsey_three_K33

namespace Four
def one4 (x y z t : Bool) := (one x y z && !t) || (!x && !y && !z && t)
def part (n a b c d : Nat) :=
  all (fun i => all (fun j => Nat.beq i j ||
    one4 (adj n a i j) (adj n b i j) (adj n c i j) (adj n d i j))
    (vertices n)) (vertices n)
def Paint4 (n : Nat) (a b c d : Graph) :=
  Simple n a ∧ Simple n b ∧ Simple n c ∧ Simple n d ∧
  ∀ i j, i < n → j < n → i ≠ j → one4 (a i j) (b i j) (c i j) (d i j) = true

theorem painted4 {n a b c d : Nat} (h : part n a b c d = true)
    (r : reflected n a = true) (s : reflected n b = true)
    (t : reflected n c = true) (u : reflected n d = true) :
    Paint4 n (adj n a) (adj n b) (adj n c) (adj n d) := by
  refine ⟨simple r, simple s, simple t, simple u, ?_⟩
  intro i j hi hj ne
  exact dropEq ne (every (every h i (below hi)) j (below hj))

def double0 : Nat := 9855532684083277402492625897391354718377814849717875070326301350142624596268076322506168011290409888568134007496214191846808074942244733677252172493849001378739741417217340556148246250891998274367081240459498365590689666137342699137689233778106964261967926350014938700389930859306845208803325189512297912534791514032144158505414720552276942206851318706248823211944060603984105437707460113535202037827450222442012543107467277669088746695990392460130081767699697980252462852411412874273669441755757610635200719111142097584996205794474199703503472876651625745964513494524493006753011136690342430039728617118077238790391822686793404392418140364226952676384622595663078362458627953569785274444631055400672051816990782975079100053044575310621138847636942374776949399719921075994161674561573712029242806005276210885085220394448678118282655447742039058456562026172762646245741627636056914061868638147137341549121466690730902530770743257156686857050637091686781764730639288255235710248910985332569009895648592940578837435616485433153147338515125685926051895458989828183874181365228203318100581950378244774983898653633549027297822905870206404542507856996057064075780513992492374566476861491143573787462427563977527536756826475033148802432516171427711890561751312885919417003463548555097390105053543286357538768257768983666999489692850178215906095731983200101260199338851288992941823849413759008422802759027586685606806710395720497800506215021266546425068166485043986250774050159557343799692471226536130254272504963132420784667886811068311819863571986207321342387102851598291114439798112084099867372070604017605056284830915565157637495893805191863248743854476889659905718570197036448928104208138244127478890346825851685787765731635086818178691361326886616374065439316363579679350700609074866714390591348325667532209140646687965147791068205119551269066662568473735109477014228735497752015444311397979970664334891336269983120594545708204304198603373218770080533393509147825966284986719855607721411570553940188854337127024876291440016994617945411160666853137340266660321424171984230993709124631876145309127299575172084201024596557251483445281025854638901559745164647735967786377830275749479840088432803351372169540042708459245670404697826893272922022107016740210566067192861264275266820113414
def gr0 := adj 87 double0
def double1 : Nat := 4548707392653820339611981041208332710765199608829635028734134278673159236571369242096878735009937680980607788135365851869346139396779335993269056609041201707020278359041142829051106242141507530256892978309320681971453595930769052815884531211934938394491616007604420498998470187450993677113903793102442096733508717656105803918075756168932613020930210639797118439077985953490191722125387452049140970758408987611430586710997405495492210210029346956395572455266646906436711533114729006261607287714176885343002610990849028360453745234287478509078750779996005685647406358098597855653738932363032758518316132256260402150032196482061900220793613164240279786824828522559691348399556741052536970254302860516254605543362019422293404078756749326879183996254441643354591509885076398103740265260650846420764905438447580464436754873097619008680589049247400852728323305628611555859446747165986761478751452261324379883912620044806707613272231127532541001799453064817178979264271424571885986750989095563001629448893709048446050418902594675025938967462422229177429572480276036150287805548347474713830544754227577741021414611297657634881939405835137491908008136669045750477253565831220356371252078763062861169517897828427329282762439369046264322413742094104759626252915191786636189230158375983613992870172976242407112227799810848363448092069165647303174738389284638243367512044950977983582613285597697162962454235940510236244590319175626939533459834780047448616480208489541892132094720857696466103489620893970530597633412457967972638048965513689662847861675980751375629764945706375871698992286314618484981936312994498010731001148766396016666476118207419727797112760580721966369594992832179282763809135671037833992578481815868152652199045993662549755491362568285369076432655133514940715110805888047730291951957425062493142710310149536945509320813121753447139367782996282299921877573244967754577050021738695050030450948609791479318676281714395418628260741342288052626305431925569427590897284501804235800549386959733114870043293630893394807470781988356505601275534965295411480268043587281520400640853120218797661869567464370296711908040262448199184343651027021004892761109555736546254312139688253207484870560827737272558137052702486396473432700494537855143874321432744813069641129787223849672424554520
def gr1 := adj 87 double1
def double2 : Nat := 252705966258545574422887836529948501142981885504042292384667816988977735919806208105410577454893075552543937709679242046166061485440024196060763934895541054440661571623848660815527064635662136566638353690163507224796275195058132644518628209168749630598346827469052174445073847884464755950122612533187621058737670369885657688012438328648264324386715784132696955570407216639188102476072730879301577856417583336075744918194624160832684173403033545351281105824377161496200102165335630989632004352295188268308812591200057147046445861700674435387077127219778385844257438151986069940865600357699863465028610813751599236621830945394585462699045724226291258392595777990208595853000905626866056453028612110896475825922947031410517375448773378921844243654193346225691462255749321361785619593532872636590655930142235251573993087134528050079178303267616005042674802329931574245976762892138773114851859125378351279418241276765760183374771892569200592873265566011652770258307707408382561311250403794545203037804395566343831148272772803963398615186460130105187252213843997035596839956393594389364728132522966130602589970669349529493258747421696533054834095560313896765107441853038421393333427719633032897349203215185758271580518931221502765327083727755740811089669884146550448420715316377722587671723897663611575530539460557663695094216558753459882712485825002141364440080892542663937966928910539158459472304033719730855328455399364061009566640634213158780632415708605017669839464148093814424954927221156747773468535600212832529491989323072961103269122048256337831671628783188133370141306350778637603926760569050125892791438983026496383201146883874737855382541305099478921915408129841989398815755833212802416661610063392892149372384252931235993647590172542901460090915188259274191770502090393929120022848139573841656360929189652800514563419415219545992992638131952776757454893356237559241391017021828848675785537125756782968971561367832319873873705587372096391179225454683088019405752735827138299262177011467034207188936567965845558818383439939041111177925012954837127805813363980003526777021899128310839296952634300391264601434925700347477388040369715917034493732895770425918572001380478704383309138928935232135798530142349990915837181073590394162081278601457040814277396325373287544406440928
def gr2 := adj 87 double2
def double3 : Nat := 1010823865034182297691551342853645942610232675967543765269316303331686256456397797429960503737824529317753793940361890197940073043796468215804941681545241233923628391708477183148967512675263825934460607425541546378225686666427845459090759880680482602091695686904597008636428915488970634517324781800618062891433248831767824500337896974766793844335385619803317208619625711735723652268083917641106593954020930618332856389292742150219978298727723017928253624930477897863217656662340277828973415817130717020368552718353968402370342382826504894869607047951645944287489970623610331477247697948980124663950780651739615607048741842819474014016563267200724684777878160761390241239759005985738266210538516817220822549267095527128104929469337810208689824074027580448720530532021838198990789357458255578544077826710853741741916927120027884065918716281373299716420081963964396026958031669449724015007757393139808239530437399264461840553232566987629238024428081992814995351545444450198669826679429745202013527464468317253837907015624954273326234087974580448191431977512712573831697744224269135104022017849100178648581339532328207807523212238924714824792675380512292958762177077169763623278759101793796047553563932966838941066907101580213821109687872266344052964440241250700995691723157917411104857127039145653289489705617666845674599946985155251074016913801592325797219004273121187229123410567569788520913983909533356646792989279747321648720820659535423971573316993188639192516311905912611907576714229250971793358358479611379661525731873486664070003271735056978188719640655127635578340112838679171682473996100635706799180784797288568573799576559832504030944154455808877921527954662446529397405408741114736595779880420653998964639878751933773982633883389753076884673529709600044679108900229148434291204709289778610815585246428067892134900566320307172821941988373289618147664294212799950872300410121214082598859190589507900420041207413959288710564509248590849127180160907287863552795798351092738377465008846018951492333843264666828737673164034021091341811825336621566533315169977526752152720491799137419541549155433170702808645033085822171304520877771243363183000708755382358312430027320326285153096934880083736807949666593677868016553784863560357196354939006461697118366225967894122858571333632
def gr3 := adj 87 double3
theorem colour : Paint4 87 gr0 gr1 gr2 gr3 :=
  painted4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def oneRow (g : Graph) (x : Nat) :=
  all (fun y => Nat.beq x y || short (keep (g y) (keep (g x) (vertices 87)))) (vertices 87)
theorem step {g : Graph} {x : Nat} (a : oneRow g x = true)
    (h : all (oneRow g) (vertices x) = true) : all (oneRow g) (vertices (x+1)) = true :=
  join a h

private theorem u0_0 : oneRow gr0 0 = true := by decide +kernel
private theorem u0_1 : oneRow gr0 1 = true := by decide +kernel
private theorem u0_2 : oneRow gr0 2 = true := by decide +kernel
private theorem u0_3 : oneRow gr0 3 = true := by decide +kernel
private theorem u0_4 : oneRow gr0 4 = true := by decide +kernel
private theorem u0_5 : oneRow gr0 5 = true := by decide +kernel
private theorem u0_6 : oneRow gr0 6 = true := by decide +kernel
private theorem u0_7 : oneRow gr0 7 = true := by decide +kernel
private theorem u0_8 : oneRow gr0 8 = true := by decide +kernel
private theorem u0_9 : oneRow gr0 9 = true := by decide +kernel
private theorem u0_10 : oneRow gr0 10 = true := by decide +kernel
private theorem u0_11 : oneRow gr0 11 = true := by decide +kernel
private theorem u0_12 : oneRow gr0 12 = true := by decide +kernel
private theorem u0_13 : oneRow gr0 13 = true := by decide +kernel
private theorem u0_14 : oneRow gr0 14 = true := by decide +kernel
private theorem u0_15 : oneRow gr0 15 = true := by decide +kernel
private theorem u0_16 : oneRow gr0 16 = true := by decide +kernel
private theorem u0_17 : oneRow gr0 17 = true := by decide +kernel
private theorem u0_18 : oneRow gr0 18 = true := by decide +kernel
private theorem u0_19 : oneRow gr0 19 = true := by decide +kernel
private theorem u0_20 : oneRow gr0 20 = true := by decide +kernel
private theorem u0_21 : oneRow gr0 21 = true := by decide +kernel
private theorem u0_22 : oneRow gr0 22 = true := by decide +kernel
private theorem u0_23 : oneRow gr0 23 = true := by decide +kernel
private theorem u0_24 : oneRow gr0 24 = true := by decide +kernel
private theorem u0_25 : oneRow gr0 25 = true := by decide +kernel
private theorem u0_26 : oneRow gr0 26 = true := by decide +kernel
private theorem u0_27 : oneRow gr0 27 = true := by decide +kernel
private theorem u0_28 : oneRow gr0 28 = true := by decide +kernel
private theorem u0_29 : oneRow gr0 29 = true := by decide +kernel
private theorem u0_30 : oneRow gr0 30 = true := by decide +kernel
private theorem u0_31 : oneRow gr0 31 = true := by decide +kernel
private theorem u0_32 : oneRow gr0 32 = true := by decide +kernel
private theorem u0_33 : oneRow gr0 33 = true := by decide +kernel
private theorem u0_34 : oneRow gr0 34 = true := by decide +kernel
private theorem u0_35 : oneRow gr0 35 = true := by decide +kernel
private theorem u0_36 : oneRow gr0 36 = true := by decide +kernel
private theorem u0_37 : oneRow gr0 37 = true := by decide +kernel
private theorem u0_38 : oneRow gr0 38 = true := by decide +kernel
private theorem u0_39 : oneRow gr0 39 = true := by decide +kernel
private theorem u0_40 : oneRow gr0 40 = true := by decide +kernel
private theorem u0_41 : oneRow gr0 41 = true := by decide +kernel
private theorem u0_42 : oneRow gr0 42 = true := by decide +kernel
private theorem u0_43 : oneRow gr0 43 = true := by decide +kernel
private theorem u0_44 : oneRow gr0 44 = true := by decide +kernel
private theorem u0_45 : oneRow gr0 45 = true := by decide +kernel
private theorem u0_46 : oneRow gr0 46 = true := by decide +kernel
private theorem u0_47 : oneRow gr0 47 = true := by decide +kernel
private theorem u0_48 : oneRow gr0 48 = true := by decide +kernel
private theorem u0_49 : oneRow gr0 49 = true := by decide +kernel
private theorem u0_50 : oneRow gr0 50 = true := by decide +kernel
private theorem u0_51 : oneRow gr0 51 = true := by decide +kernel
private theorem u0_52 : oneRow gr0 52 = true := by decide +kernel
private theorem u0_53 : oneRow gr0 53 = true := by decide +kernel
private theorem u0_54 : oneRow gr0 54 = true := by decide +kernel
private theorem u0_55 : oneRow gr0 55 = true := by decide +kernel
private theorem u0_56 : oneRow gr0 56 = true := by decide +kernel
private theorem u0_57 : oneRow gr0 57 = true := by decide +kernel
private theorem u0_58 : oneRow gr0 58 = true := by decide +kernel
private theorem u0_59 : oneRow gr0 59 = true := by decide +kernel
private theorem u0_60 : oneRow gr0 60 = true := by decide +kernel
private theorem u0_61 : oneRow gr0 61 = true := by decide +kernel
private theorem u0_62 : oneRow gr0 62 = true := by decide +kernel
private theorem u0_63 : oneRow gr0 63 = true := by decide +kernel
private theorem u0_64 : oneRow gr0 64 = true := by decide +kernel
private theorem u0_65 : oneRow gr0 65 = true := by decide +kernel
private theorem u0_66 : oneRow gr0 66 = true := by decide +kernel
private theorem u0_67 : oneRow gr0 67 = true := by decide +kernel
private theorem u0_68 : oneRow gr0 68 = true := by decide +kernel
private theorem u0_69 : oneRow gr0 69 = true := by decide +kernel
private theorem u0_70 : oneRow gr0 70 = true := by decide +kernel
private theorem u0_71 : oneRow gr0 71 = true := by decide +kernel
private theorem u0_72 : oneRow gr0 72 = true := by decide +kernel
private theorem u0_73 : oneRow gr0 73 = true := by decide +kernel
private theorem u0_74 : oneRow gr0 74 = true := by decide +kernel
private theorem u0_75 : oneRow gr0 75 = true := by decide +kernel
private theorem u0_76 : oneRow gr0 76 = true := by decide +kernel
private theorem u0_77 : oneRow gr0 77 = true := by decide +kernel
private theorem u0_78 : oneRow gr0 78 = true := by decide +kernel
private theorem u0_79 : oneRow gr0 79 = true := by decide +kernel
private theorem u0_80 : oneRow gr0 80 = true := by decide +kernel
private theorem u0_81 : oneRow gr0 81 = true := by decide +kernel
private theorem u0_82 : oneRow gr0 82 = true := by decide +kernel
private theorem u0_83 : oneRow gr0 83 = true := by decide +kernel
private theorem u0_84 : oneRow gr0 84 = true := by decide +kernel
private theorem u0_85 : oneRow gr0 85 = true := by decide +kernel
private theorem u0_86 : oneRow gr0 86 = true := by decide +kernel
theorem c0 : Square 87 gr0 := squareOK (
  step u0_86 (
  step u0_85 (
  step u0_84 (
  step u0_83 (
  step u0_82 (
  step u0_81 (
  step u0_80 (
  step u0_79 (
  step u0_78 (
  step u0_77 (
  step u0_76 (
  step u0_75 (
  step u0_74 (
  step u0_73 (
  step u0_72 (
  step u0_71 (
  step u0_70 (
  step u0_69 (
  step u0_68 (
  step u0_67 (
  step u0_66 (
  step u0_65 (
  step u0_64 (
  step u0_63 (
  step u0_62 (
  step u0_61 (
  step u0_60 (
  step u0_59 (
  step u0_58 (
  step u0_57 (
  step u0_56 (
  step u0_55 (
  step u0_54 (
  step u0_53 (
  step u0_52 (
  step u0_51 (
  step u0_50 (
  step u0_49 (
  step u0_48 (
  step u0_47 (
  step u0_46 (
  step u0_45 (
  step u0_44 (
  step u0_43 (
  step u0_42 (
  step u0_41 (
  step u0_40 (
  step u0_39 (
  step u0_38 (
  step u0_37 (
  step u0_36 (
  step u0_35 (
  step u0_34 (
  step u0_33 (
  step u0_32 (
  step u0_31 (
  step u0_30 (
  step u0_29 (
  step u0_28 (
  step u0_27 (
  step u0_26 (
  step u0_25 (
  step u0_24 (
  step u0_23 (
  step u0_22 (
  step u0_21 (
  step u0_20 (
  step u0_19 (
  step u0_18 (
  step u0_17 (
  step u0_16 (
  step u0_15 (
  step u0_14 (
  step u0_13 (
  step u0_12 (
  step u0_11 (
  step u0_10 (
  step u0_9 (
  step u0_8 (
  step u0_7 (
  step u0_6 (
  step u0_5 (
  step u0_4 (
  step u0_3 (
  step u0_2 (
  step u0_1 (
  step u0_0 (
  rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem u1_0 : oneRow gr1 0 = true := by decide +kernel
private theorem u1_1 : oneRow gr1 1 = true := by decide +kernel
private theorem u1_2 : oneRow gr1 2 = true := by decide +kernel
private theorem u1_3 : oneRow gr1 3 = true := by decide +kernel
private theorem u1_4 : oneRow gr1 4 = true := by decide +kernel
private theorem u1_5 : oneRow gr1 5 = true := by decide +kernel
private theorem u1_6 : oneRow gr1 6 = true := by decide +kernel
private theorem u1_7 : oneRow gr1 7 = true := by decide +kernel
private theorem u1_8 : oneRow gr1 8 = true := by decide +kernel
private theorem u1_9 : oneRow gr1 9 = true := by decide +kernel
private theorem u1_10 : oneRow gr1 10 = true := by decide +kernel
private theorem u1_11 : oneRow gr1 11 = true := by decide +kernel
private theorem u1_12 : oneRow gr1 12 = true := by decide +kernel
private theorem u1_13 : oneRow gr1 13 = true := by decide +kernel
private theorem u1_14 : oneRow gr1 14 = true := by decide +kernel
private theorem u1_15 : oneRow gr1 15 = true := by decide +kernel
private theorem u1_16 : oneRow gr1 16 = true := by decide +kernel
private theorem u1_17 : oneRow gr1 17 = true := by decide +kernel
private theorem u1_18 : oneRow gr1 18 = true := by decide +kernel
private theorem u1_19 : oneRow gr1 19 = true := by decide +kernel
private theorem u1_20 : oneRow gr1 20 = true := by decide +kernel
private theorem u1_21 : oneRow gr1 21 = true := by decide +kernel
private theorem u1_22 : oneRow gr1 22 = true := by decide +kernel
private theorem u1_23 : oneRow gr1 23 = true := by decide +kernel
private theorem u1_24 : oneRow gr1 24 = true := by decide +kernel
private theorem u1_25 : oneRow gr1 25 = true := by decide +kernel
private theorem u1_26 : oneRow gr1 26 = true := by decide +kernel
private theorem u1_27 : oneRow gr1 27 = true := by decide +kernel
private theorem u1_28 : oneRow gr1 28 = true := by decide +kernel
private theorem u1_29 : oneRow gr1 29 = true := by decide +kernel
private theorem u1_30 : oneRow gr1 30 = true := by decide +kernel
private theorem u1_31 : oneRow gr1 31 = true := by decide +kernel
private theorem u1_32 : oneRow gr1 32 = true := by decide +kernel
private theorem u1_33 : oneRow gr1 33 = true := by decide +kernel
private theorem u1_34 : oneRow gr1 34 = true := by decide +kernel
private theorem u1_35 : oneRow gr1 35 = true := by decide +kernel
private theorem u1_36 : oneRow gr1 36 = true := by decide +kernel
private theorem u1_37 : oneRow gr1 37 = true := by decide +kernel
private theorem u1_38 : oneRow gr1 38 = true := by decide +kernel
private theorem u1_39 : oneRow gr1 39 = true := by decide +kernel
private theorem u1_40 : oneRow gr1 40 = true := by decide +kernel
private theorem u1_41 : oneRow gr1 41 = true := by decide +kernel
private theorem u1_42 : oneRow gr1 42 = true := by decide +kernel
private theorem u1_43 : oneRow gr1 43 = true := by decide +kernel
private theorem u1_44 : oneRow gr1 44 = true := by decide +kernel
private theorem u1_45 : oneRow gr1 45 = true := by decide +kernel
private theorem u1_46 : oneRow gr1 46 = true := by decide +kernel
private theorem u1_47 : oneRow gr1 47 = true := by decide +kernel
private theorem u1_48 : oneRow gr1 48 = true := by decide +kernel
private theorem u1_49 : oneRow gr1 49 = true := by decide +kernel
private theorem u1_50 : oneRow gr1 50 = true := by decide +kernel
private theorem u1_51 : oneRow gr1 51 = true := by decide +kernel
private theorem u1_52 : oneRow gr1 52 = true := by decide +kernel
private theorem u1_53 : oneRow gr1 53 = true := by decide +kernel
private theorem u1_54 : oneRow gr1 54 = true := by decide +kernel
private theorem u1_55 : oneRow gr1 55 = true := by decide +kernel
private theorem u1_56 : oneRow gr1 56 = true := by decide +kernel
private theorem u1_57 : oneRow gr1 57 = true := by decide +kernel
private theorem u1_58 : oneRow gr1 58 = true := by decide +kernel
private theorem u1_59 : oneRow gr1 59 = true := by decide +kernel
private theorem u1_60 : oneRow gr1 60 = true := by decide +kernel
private theorem u1_61 : oneRow gr1 61 = true := by decide +kernel
private theorem u1_62 : oneRow gr1 62 = true := by decide +kernel
private theorem u1_63 : oneRow gr1 63 = true := by decide +kernel
private theorem u1_64 : oneRow gr1 64 = true := by decide +kernel
private theorem u1_65 : oneRow gr1 65 = true := by decide +kernel
private theorem u1_66 : oneRow gr1 66 = true := by decide +kernel
private theorem u1_67 : oneRow gr1 67 = true := by decide +kernel
private theorem u1_68 : oneRow gr1 68 = true := by decide +kernel
private theorem u1_69 : oneRow gr1 69 = true := by decide +kernel
private theorem u1_70 : oneRow gr1 70 = true := by decide +kernel
private theorem u1_71 : oneRow gr1 71 = true := by decide +kernel
private theorem u1_72 : oneRow gr1 72 = true := by decide +kernel
private theorem u1_73 : oneRow gr1 73 = true := by decide +kernel
private theorem u1_74 : oneRow gr1 74 = true := by decide +kernel
private theorem u1_75 : oneRow gr1 75 = true := by decide +kernel
private theorem u1_76 : oneRow gr1 76 = true := by decide +kernel
private theorem u1_77 : oneRow gr1 77 = true := by decide +kernel
private theorem u1_78 : oneRow gr1 78 = true := by decide +kernel
private theorem u1_79 : oneRow gr1 79 = true := by decide +kernel
private theorem u1_80 : oneRow gr1 80 = true := by decide +kernel
private theorem u1_81 : oneRow gr1 81 = true := by decide +kernel
private theorem u1_82 : oneRow gr1 82 = true := by decide +kernel
private theorem u1_83 : oneRow gr1 83 = true := by decide +kernel
private theorem u1_84 : oneRow gr1 84 = true := by decide +kernel
private theorem u1_85 : oneRow gr1 85 = true := by decide +kernel
private theorem u1_86 : oneRow gr1 86 = true := by decide +kernel
theorem c1 : Square 87 gr1 := squareOK (
  step u1_86 (
  step u1_85 (
  step u1_84 (
  step u1_83 (
  step u1_82 (
  step u1_81 (
  step u1_80 (
  step u1_79 (
  step u1_78 (
  step u1_77 (
  step u1_76 (
  step u1_75 (
  step u1_74 (
  step u1_73 (
  step u1_72 (
  step u1_71 (
  step u1_70 (
  step u1_69 (
  step u1_68 (
  step u1_67 (
  step u1_66 (
  step u1_65 (
  step u1_64 (
  step u1_63 (
  step u1_62 (
  step u1_61 (
  step u1_60 (
  step u1_59 (
  step u1_58 (
  step u1_57 (
  step u1_56 (
  step u1_55 (
  step u1_54 (
  step u1_53 (
  step u1_52 (
  step u1_51 (
  step u1_50 (
  step u1_49 (
  step u1_48 (
  step u1_47 (
  step u1_46 (
  step u1_45 (
  step u1_44 (
  step u1_43 (
  step u1_42 (
  step u1_41 (
  step u1_40 (
  step u1_39 (
  step u1_38 (
  step u1_37 (
  step u1_36 (
  step u1_35 (
  step u1_34 (
  step u1_33 (
  step u1_32 (
  step u1_31 (
  step u1_30 (
  step u1_29 (
  step u1_28 (
  step u1_27 (
  step u1_26 (
  step u1_25 (
  step u1_24 (
  step u1_23 (
  step u1_22 (
  step u1_21 (
  step u1_20 (
  step u1_19 (
  step u1_18 (
  step u1_17 (
  step u1_16 (
  step u1_15 (
  step u1_14 (
  step u1_13 (
  step u1_12 (
  step u1_11 (
  step u1_10 (
  step u1_9 (
  step u1_8 (
  step u1_7 (
  step u1_6 (
  step u1_5 (
  step u1_4 (
  step u1_3 (
  step u1_2 (
  step u1_1 (
  step u1_0 (
  rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem u2_0 : row gr2 false 0 3 87 0 = true := by decide +kernel
private theorem u2_1 : row gr2 false 0 3 87 1 = true := by decide +kernel
private theorem u2_2 : row gr2 false 0 3 87 2 = true := by decide +kernel
private theorem u2_3 : row gr2 false 0 3 87 3 = true := by decide +kernel
private theorem u2_4 : row gr2 false 0 3 87 4 = true := by decide +kernel
private theorem u2_5 : row gr2 false 0 3 87 5 = true := by decide +kernel
private theorem u2_6 : row gr2 false 0 3 87 6 = true := by decide +kernel
private theorem u2_7 : row gr2 false 0 3 87 7 = true := by decide +kernel
private theorem u2_8 : row gr2 false 0 3 87 8 = true := by decide +kernel
private theorem u2_9 : row gr2 false 0 3 87 9 = true := by decide +kernel
private theorem u2_10 : row gr2 false 0 3 87 10 = true := by decide +kernel
private theorem u2_11 : row gr2 false 0 3 87 11 = true := by decide +kernel
private theorem u2_12 : row gr2 false 0 3 87 12 = true := by decide +kernel
private theorem u2_13 : row gr2 false 0 3 87 13 = true := by decide +kernel
private theorem u2_14 : row gr2 false 0 3 87 14 = true := by decide +kernel
private theorem u2_15 : row gr2 false 0 3 87 15 = true := by decide +kernel
private theorem u2_16 : row gr2 false 0 3 87 16 = true := by decide +kernel
private theorem u2_17 : row gr2 false 0 3 87 17 = true := by decide +kernel
private theorem u2_18 : row gr2 false 0 3 87 18 = true := by decide +kernel
private theorem u2_19 : row gr2 false 0 3 87 19 = true := by decide +kernel
private theorem u2_20 : row gr2 false 0 3 87 20 = true := by decide +kernel
private theorem u2_21 : row gr2 false 0 3 87 21 = true := by decide +kernel
private theorem u2_22 : row gr2 false 0 3 87 22 = true := by decide +kernel
private theorem u2_23 : row gr2 false 0 3 87 23 = true := by decide +kernel
private theorem u2_24 : row gr2 false 0 3 87 24 = true := by decide +kernel
private theorem u2_25 : row gr2 false 0 3 87 25 = true := by decide +kernel
private theorem u2_26 : row gr2 false 0 3 87 26 = true := by decide +kernel
private theorem u2_27 : row gr2 false 0 3 87 27 = true := by decide +kernel
private theorem u2_28 : row gr2 false 0 3 87 28 = true := by decide +kernel
private theorem u2_29 : row gr2 false 0 3 87 29 = true := by decide +kernel
private theorem u2_30 : row gr2 false 0 3 87 30 = true := by decide +kernel
private theorem u2_31 : row gr2 false 0 3 87 31 = true := by decide +kernel
private theorem u2_32 : row gr2 false 0 3 87 32 = true := by decide +kernel
private theorem u2_33 : row gr2 false 0 3 87 33 = true := by decide +kernel
private theorem u2_34 : row gr2 false 0 3 87 34 = true := by decide +kernel
private theorem u2_35 : row gr2 false 0 3 87 35 = true := by decide +kernel
private theorem u2_36 : row gr2 false 0 3 87 36 = true := by decide +kernel
private theorem u2_37 : row gr2 false 0 3 87 37 = true := by decide +kernel
private theorem u2_38 : row gr2 false 0 3 87 38 = true := by decide +kernel
private theorem u2_39 : row gr2 false 0 3 87 39 = true := by decide +kernel
private theorem u2_40 : row gr2 false 0 3 87 40 = true := by decide +kernel
private theorem u2_41 : row gr2 false 0 3 87 41 = true := by decide +kernel
private theorem u2_42 : row gr2 false 0 3 87 42 = true := by decide +kernel
private theorem u2_43 : row gr2 false 0 3 87 43 = true := by decide +kernel
private theorem u2_44 : row gr2 false 0 3 87 44 = true := by decide +kernel
private theorem u2_45 : row gr2 false 0 3 87 45 = true := by decide +kernel
private theorem u2_46 : row gr2 false 0 3 87 46 = true := by decide +kernel
private theorem u2_47 : row gr2 false 0 3 87 47 = true := by decide +kernel
private theorem u2_48 : row gr2 false 0 3 87 48 = true := by decide +kernel
private theorem u2_49 : row gr2 false 0 3 87 49 = true := by decide +kernel
private theorem u2_50 : row gr2 false 0 3 87 50 = true := by decide +kernel
private theorem u2_51 : row gr2 false 0 3 87 51 = true := by decide +kernel
private theorem u2_52 : row gr2 false 0 3 87 52 = true := by decide +kernel
private theorem u2_53 : row gr2 false 0 3 87 53 = true := by decide +kernel
private theorem u2_54 : row gr2 false 0 3 87 54 = true := by decide +kernel
private theorem u2_55 : row gr2 false 0 3 87 55 = true := by decide +kernel
private theorem u2_56 : row gr2 false 0 3 87 56 = true := by decide +kernel
private theorem u2_57 : row gr2 false 0 3 87 57 = true := by decide +kernel
private theorem u2_58 : row gr2 false 0 3 87 58 = true := by decide +kernel
private theorem u2_59 : row gr2 false 0 3 87 59 = true := by decide +kernel
private theorem u2_60 : row gr2 false 0 3 87 60 = true := by decide +kernel
private theorem u2_61 : row gr2 false 0 3 87 61 = true := by decide +kernel
private theorem u2_62 : row gr2 false 0 3 87 62 = true := by decide +kernel
private theorem u2_63 : row gr2 false 0 3 87 63 = true := by decide +kernel
private theorem u2_64 : row gr2 false 0 3 87 64 = true := by decide +kernel
private theorem u2_65 : row gr2 false 0 3 87 65 = true := by decide +kernel
private theorem u2_66 : row gr2 false 0 3 87 66 = true := by decide +kernel
private theorem u2_67 : row gr2 false 0 3 87 67 = true := by decide +kernel
private theorem u2_68 : row gr2 false 0 3 87 68 = true := by decide +kernel
private theorem u2_69 : row gr2 false 0 3 87 69 = true := by decide +kernel
private theorem u2_70 : row gr2 false 0 3 87 70 = true := by decide +kernel
private theorem u2_71 : row gr2 false 0 3 87 71 = true := by decide +kernel
private theorem u2_72 : row gr2 false 0 3 87 72 = true := by decide +kernel
private theorem u2_73 : row gr2 false 0 3 87 73 = true := by decide +kernel
private theorem u2_74 : row gr2 false 0 3 87 74 = true := by decide +kernel
private theorem u2_75 : row gr2 false 0 3 87 75 = true := by decide +kernel
private theorem u2_76 : row gr2 false 0 3 87 76 = true := by decide +kernel
private theorem u2_77 : row gr2 false 0 3 87 77 = true := by decide +kernel
private theorem u2_78 : row gr2 false 0 3 87 78 = true := by decide +kernel
private theorem u2_79 : row gr2 false 0 3 87 79 = true := by decide +kernel
private theorem u2_80 : row gr2 false 0 3 87 80 = true := by decide +kernel
private theorem u2_81 : row gr2 false 0 3 87 81 = true := by decide +kernel
private theorem u2_82 : row gr2 false 0 3 87 82 = true := by decide +kernel
private theorem u2_83 : row gr2 false 0 3 87 83 = true := by decide +kernel
private theorem u2_84 : row gr2 false 0 3 87 84 = true := by decide +kernel
private theorem u2_85 : row gr2 false 0 3 87 85 = true := by decide +kernel
private theorem u2_86 : row gr2 false 0 3 87 86 = true := by decide +kernel
theorem c2 : Complete gr2 4 87 := assemble (d := 3) (noCut _) (
  addRow u2_86 (
  addRow u2_85 (
  addRow u2_84 (
  addRow u2_83 (
  addRow u2_82 (
  addRow u2_81 (
  addRow u2_80 (
  addRow u2_79 (
  addRow u2_78 (
  addRow u2_77 (
  addRow u2_76 (
  addRow u2_75 (
  addRow u2_74 (
  addRow u2_73 (
  addRow u2_72 (
  addRow u2_71 (
  addRow u2_70 (
  addRow u2_69 (
  addRow u2_68 (
  addRow u2_67 (
  addRow u2_66 (
  addRow u2_65 (
  addRow u2_64 (
  addRow u2_63 (
  addRow u2_62 (
  addRow u2_61 (
  addRow u2_60 (
  addRow u2_59 (
  addRow u2_58 (
  addRow u2_57 (
  addRow u2_56 (
  addRow u2_55 (
  addRow u2_54 (
  addRow u2_53 (
  addRow u2_52 (
  addRow u2_51 (
  addRow u2_50 (
  addRow u2_49 (
  addRow u2_48 (
  addRow u2_47 (
  addRow u2_46 (
  addRow u2_45 (
  addRow u2_44 (
  addRow u2_43 (
  addRow u2_42 (
  addRow u2_41 (
  addRow u2_40 (
  addRow u2_39 (
  addRow u2_38 (
  addRow u2_37 (
  addRow u2_36 (
  addRow u2_35 (
  addRow u2_34 (
  addRow u2_33 (
  addRow u2_32 (
  addRow u2_31 (
  addRow u2_30 (
  addRow u2_29 (
  addRow u2_28 (
  addRow u2_27 (
  addRow u2_26 (
  addRow u2_25 (
  addRow u2_24 (
  addRow u2_23 (
  addRow u2_22 (
  addRow u2_21 (
  addRow u2_20 (
  addRow u2_19 (
  addRow u2_18 (
  addRow u2_17 (
  addRow u2_16 (
  addRow u2_15 (
  addRow u2_14 (
  addRow u2_13 (
  addRow u2_12 (
  addRow u2_11 (
  addRow u2_10 (
  addRow u2_9 (
  addRow u2_8 (
  addRow u2_7 (
  addRow u2_6 (
  addRow u2_5 (
  addRow u2_4 (
  addRow u2_3 (
  addRow u2_2 (
  addRow u2_1 (
  addRow u2_0 (
  rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem u3_0 : row gr3 false 0 3 87 0 = true := by decide +kernel
private theorem u3_1 : row gr3 false 0 3 87 1 = true := by decide +kernel
private theorem u3_2 : row gr3 false 0 3 87 2 = true := by decide +kernel
private theorem u3_3 : row gr3 false 0 3 87 3 = true := by decide +kernel
private theorem u3_4 : row gr3 false 0 3 87 4 = true := by decide +kernel
private theorem u3_5 : row gr3 false 0 3 87 5 = true := by decide +kernel
private theorem u3_6 : row gr3 false 0 3 87 6 = true := by decide +kernel
private theorem u3_7 : row gr3 false 0 3 87 7 = true := by decide +kernel
private theorem u3_8 : row gr3 false 0 3 87 8 = true := by decide +kernel
private theorem u3_9 : row gr3 false 0 3 87 9 = true := by decide +kernel
private theorem u3_10 : row gr3 false 0 3 87 10 = true := by decide +kernel
private theorem u3_11 : row gr3 false 0 3 87 11 = true := by decide +kernel
private theorem u3_12 : row gr3 false 0 3 87 12 = true := by decide +kernel
private theorem u3_13 : row gr3 false 0 3 87 13 = true := by decide +kernel
private theorem u3_14 : row gr3 false 0 3 87 14 = true := by decide +kernel
private theorem u3_15 : row gr3 false 0 3 87 15 = true := by decide +kernel
private theorem u3_16 : row gr3 false 0 3 87 16 = true := by decide +kernel
private theorem u3_17 : row gr3 false 0 3 87 17 = true := by decide +kernel
private theorem u3_18 : row gr3 false 0 3 87 18 = true := by decide +kernel
private theorem u3_19 : row gr3 false 0 3 87 19 = true := by decide +kernel
private theorem u3_20 : row gr3 false 0 3 87 20 = true := by decide +kernel
private theorem u3_21 : row gr3 false 0 3 87 21 = true := by decide +kernel
private theorem u3_22 : row gr3 false 0 3 87 22 = true := by decide +kernel
private theorem u3_23 : row gr3 false 0 3 87 23 = true := by decide +kernel
private theorem u3_24 : row gr3 false 0 3 87 24 = true := by decide +kernel
private theorem u3_25 : row gr3 false 0 3 87 25 = true := by decide +kernel
private theorem u3_26 : row gr3 false 0 3 87 26 = true := by decide +kernel
private theorem u3_27 : row gr3 false 0 3 87 27 = true := by decide +kernel
private theorem u3_28 : row gr3 false 0 3 87 28 = true := by decide +kernel
private theorem u3_29 : row gr3 false 0 3 87 29 = true := by decide +kernel
private theorem u3_30 : row gr3 false 0 3 87 30 = true := by decide +kernel
private theorem u3_31 : row gr3 false 0 3 87 31 = true := by decide +kernel
private theorem u3_32 : row gr3 false 0 3 87 32 = true := by decide +kernel
private theorem u3_33 : row gr3 false 0 3 87 33 = true := by decide +kernel
private theorem u3_34 : row gr3 false 0 3 87 34 = true := by decide +kernel
private theorem u3_35 : row gr3 false 0 3 87 35 = true := by decide +kernel
private theorem u3_36 : row gr3 false 0 3 87 36 = true := by decide +kernel
private theorem u3_37 : row gr3 false 0 3 87 37 = true := by decide +kernel
private theorem u3_38 : row gr3 false 0 3 87 38 = true := by decide +kernel
private theorem u3_39 : row gr3 false 0 3 87 39 = true := by decide +kernel
private theorem u3_40 : row gr3 false 0 3 87 40 = true := by decide +kernel
private theorem u3_41 : row gr3 false 0 3 87 41 = true := by decide +kernel
private theorem u3_42 : row gr3 false 0 3 87 42 = true := by decide +kernel
private theorem u3_43 : row gr3 false 0 3 87 43 = true := by decide +kernel
private theorem u3_44 : row gr3 false 0 3 87 44 = true := by decide +kernel
private theorem u3_45 : row gr3 false 0 3 87 45 = true := by decide +kernel
private theorem u3_46 : row gr3 false 0 3 87 46 = true := by decide +kernel
private theorem u3_47 : row gr3 false 0 3 87 47 = true := by decide +kernel
private theorem u3_48 : row gr3 false 0 3 87 48 = true := by decide +kernel
private theorem u3_49 : row gr3 false 0 3 87 49 = true := by decide +kernel
private theorem u3_50 : row gr3 false 0 3 87 50 = true := by decide +kernel
private theorem u3_51 : row gr3 false 0 3 87 51 = true := by decide +kernel
private theorem u3_52 : row gr3 false 0 3 87 52 = true := by decide +kernel
private theorem u3_53 : row gr3 false 0 3 87 53 = true := by decide +kernel
private theorem u3_54 : row gr3 false 0 3 87 54 = true := by decide +kernel
private theorem u3_55 : row gr3 false 0 3 87 55 = true := by decide +kernel
private theorem u3_56 : row gr3 false 0 3 87 56 = true := by decide +kernel
private theorem u3_57 : row gr3 false 0 3 87 57 = true := by decide +kernel
private theorem u3_58 : row gr3 false 0 3 87 58 = true := by decide +kernel
private theorem u3_59 : row gr3 false 0 3 87 59 = true := by decide +kernel
private theorem u3_60 : row gr3 false 0 3 87 60 = true := by decide +kernel
private theorem u3_61 : row gr3 false 0 3 87 61 = true := by decide +kernel
private theorem u3_62 : row gr3 false 0 3 87 62 = true := by decide +kernel
private theorem u3_63 : row gr3 false 0 3 87 63 = true := by decide +kernel
private theorem u3_64 : row gr3 false 0 3 87 64 = true := by decide +kernel
private theorem u3_65 : row gr3 false 0 3 87 65 = true := by decide +kernel
private theorem u3_66 : row gr3 false 0 3 87 66 = true := by decide +kernel
private theorem u3_67 : row gr3 false 0 3 87 67 = true := by decide +kernel
private theorem u3_68 : row gr3 false 0 3 87 68 = true := by decide +kernel
private theorem u3_69 : row gr3 false 0 3 87 69 = true := by decide +kernel
private theorem u3_70 : row gr3 false 0 3 87 70 = true := by decide +kernel
private theorem u3_71 : row gr3 false 0 3 87 71 = true := by decide +kernel
private theorem u3_72 : row gr3 false 0 3 87 72 = true := by decide +kernel
private theorem u3_73 : row gr3 false 0 3 87 73 = true := by decide +kernel
private theorem u3_74 : row gr3 false 0 3 87 74 = true := by decide +kernel
private theorem u3_75 : row gr3 false 0 3 87 75 = true := by decide +kernel
private theorem u3_76 : row gr3 false 0 3 87 76 = true := by decide +kernel
private theorem u3_77 : row gr3 false 0 3 87 77 = true := by decide +kernel
private theorem u3_78 : row gr3 false 0 3 87 78 = true := by decide +kernel
private theorem u3_79 : row gr3 false 0 3 87 79 = true := by decide +kernel
private theorem u3_80 : row gr3 false 0 3 87 80 = true := by decide +kernel
private theorem u3_81 : row gr3 false 0 3 87 81 = true := by decide +kernel
private theorem u3_82 : row gr3 false 0 3 87 82 = true := by decide +kernel
private theorem u3_83 : row gr3 false 0 3 87 83 = true := by decide +kernel
private theorem u3_84 : row gr3 false 0 3 87 84 = true := by decide +kernel
private theorem u3_85 : row gr3 false 0 3 87 85 = true := by decide +kernel
private theorem u3_86 : row gr3 false 0 3 87 86 = true := by decide +kernel
theorem c3 : Complete gr3 4 87 := assemble (d := 3) (noCut _) (
  addRow u3_86 (
  addRow u3_85 (
  addRow u3_84 (
  addRow u3_83 (
  addRow u3_82 (
  addRow u3_81 (
  addRow u3_80 (
  addRow u3_79 (
  addRow u3_78 (
  addRow u3_77 (
  addRow u3_76 (
  addRow u3_75 (
  addRow u3_74 (
  addRow u3_73 (
  addRow u3_72 (
  addRow u3_71 (
  addRow u3_70 (
  addRow u3_69 (
  addRow u3_68 (
  addRow u3_67 (
  addRow u3_66 (
  addRow u3_65 (
  addRow u3_64 (
  addRow u3_63 (
  addRow u3_62 (
  addRow u3_61 (
  addRow u3_60 (
  addRow u3_59 (
  addRow u3_58 (
  addRow u3_57 (
  addRow u3_56 (
  addRow u3_55 (
  addRow u3_54 (
  addRow u3_53 (
  addRow u3_52 (
  addRow u3_51 (
  addRow u3_50 (
  addRow u3_49 (
  addRow u3_48 (
  addRow u3_47 (
  addRow u3_46 (
  addRow u3_45 (
  addRow u3_44 (
  addRow u3_43 (
  addRow u3_42 (
  addRow u3_41 (
  addRow u3_40 (
  addRow u3_39 (
  addRow u3_38 (
  addRow u3_37 (
  addRow u3_36 (
  addRow u3_35 (
  addRow u3_34 (
  addRow u3_33 (
  addRow u3_32 (
  addRow u3_31 (
  addRow u3_30 (
  addRow u3_29 (
  addRow u3_28 (
  addRow u3_27 (
  addRow u3_26 (
  addRow u3_25 (
  addRow u3_24 (
  addRow u3_23 (
  addRow u3_22 (
  addRow u3_21 (
  addRow u3_20 (
  addRow u3_19 (
  addRow u3_18 (
  addRow u3_17 (
  addRow u3_16 (
  addRow u3_15 (
  addRow u3_14 (
  addRow u3_13 (
  addRow u3_12 (
  addRow u3_11 (
  addRow u3_10 (
  addRow u3_9 (
  addRow u3_8 (
  addRow u3_7 (
  addRow u3_6 (
  addRow u3_5 (
  addRow u3_4 (
  addRow u3_3 (
  addRow u3_2 (
  addRow u3_1 (
  addRow u3_0 (
  rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Four

theorem ramsey_C4_C4_K4_K4 : ∃ a b c d, Four.Paint4 87 a b c d ∧
    Square 87 a ∧ Square 87 b ∧ Complete c 4 87 ∧ Complete d 4 87 :=
  ⟨_, _, _, _, Four.colour, Four.c0, Four.c1, Four.c2, Four.c3⟩

#print axioms ramsey_C4_C4_K4_K4
