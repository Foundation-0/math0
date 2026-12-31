import K8
open Check
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace K9
def k9 : Nat := 8872941716969486177061218095835731199888482411414457834569873856790757533184397101612594421052802038983307711145896025761159243210676071266927876199005601928669226078745874740509527515954191937662015563033243711977431125511565298686400067238452583074329879841939644196490065474419601653362294164345712349038603576357108386767330548404504833193466853849211345192381193096249800944034231911414678702803091881301907546701506709663966941357207328326150959781221459589621845527195912233433892580068122382091604774326222172697714873621458669188422806180308738665249954439313362131112725476765075303836813019175307865337329817191445341773668394981215016840542528529246783207625020928691653871012018368372218924954220045267008105756493571344961913023314524211174249003740762760090296771093288704419622343089799954133138616087759837812936640285938161529932246250029141835373372504619939532208395968441320911907676791708808379709997689482151614080807504180837602071530875141771436754785805087793238591788062397073984515308973406308992041701396992238118424818833995745012725283697350885854482365320917158056434962271094790078419280789608169413203817012226814541796922643655377335213191088847219816493576194171116465318532268527920829220614284148130605960390507953182312240412593857783089159525014722174082514018442468005068894623304594982603251479912560131431605269141967252003216021660217078720591383077697505762714059400854561763408903755067657489163754548025365022771167813792152480368013425299018962424026250550412630834507496726845159152608143388958196500815881010539730864651306707237969364054049454325266016179226821263189154525273033241642657754961077116425060997042477255715168490514913757880592

def red := adj 75 k9
def blue := nonedge 75 k9
theorem valid : reflected 75 k9 = true := by decide +kernel
private theorem left0 : row red true 0 2 75 0 = true := by decide +kernel
private theorem left1 : row red true 0 2 75 1 = true := by decide +kernel
private theorem left2 : row red true 0 2 75 2 = true := by decide +kernel
private theorem left3 : row red true 0 2 75 3 = true := by decide +kernel
private theorem left4 : row red true 0 2 75 4 = true := by decide +kernel
private theorem left5 : row red true 0 2 75 5 = true := by decide +kernel
private theorem left6 : row red true 0 2 75 6 = true := by decide +kernel
private theorem left7 : row red true 0 2 75 7 = true := by decide +kernel
private theorem left8 : row red true 0 2 75 8 = true := by decide +kernel
private theorem left9 : row red true 0 2 75 9 = true := by decide +kernel
private theorem left10 : row red true 0 2 75 10 = true := by decide +kernel
private theorem left11 : row red true 0 2 75 11 = true := by decide +kernel
private theorem left12 : row red true 0 2 75 12 = true := by decide +kernel
private theorem left13 : row red true 0 2 75 13 = true := by decide +kernel
private theorem left14 : row red true 0 2 75 14 = true := by decide +kernel
private theorem left15 : row red true 0 2 75 15 = true := by decide +kernel
private theorem left16 : row red true 0 2 75 16 = true := by decide +kernel
private theorem left17 : row red true 0 2 75 17 = true := by decide +kernel
private theorem left18 : row red true 0 2 75 18 = true := by decide +kernel
private theorem left19 : row red true 0 2 75 19 = true := by decide +kernel
private theorem left20 : row red true 0 2 75 20 = true := by decide +kernel
private theorem left21 : row red true 0 2 75 21 = true := by decide +kernel
private theorem left22 : row red true 0 2 75 22 = true := by decide +kernel
private theorem left23 : row red true 0 2 75 23 = true := by decide +kernel
private theorem left24 : row red true 0 2 75 24 = true := by decide +kernel
private theorem left25 : row red true 0 2 75 25 = true := by decide +kernel
private theorem left26 : row red true 0 2 75 26 = true := by decide +kernel
private theorem left27 : row red true 0 2 75 27 = true := by decide +kernel
private theorem left28 : row red true 0 2 75 28 = true := by decide +kernel
private theorem left29 : row red true 0 2 75 29 = true := by decide +kernel
private theorem left30 : row red true 0 2 75 30 = true := by decide +kernel
private theorem left31 : row red true 0 2 75 31 = true := by decide +kernel
private theorem left32 : row red true 0 2 75 32 = true := by decide +kernel
private theorem left33 : row red true 0 2 75 33 = true := by decide +kernel
private theorem left34 : row red true 0 2 75 34 = true := by decide +kernel
private theorem left35 : row red true 0 2 75 35 = true := by decide +kernel
private theorem left36 : row red true 0 2 75 36 = true := by decide +kernel
private theorem left37 : row red true 0 2 75 37 = true := by decide +kernel
private theorem left38 : row red true 0 2 75 38 = true := by decide +kernel
private theorem left39 : row red true 0 2 75 39 = true := by decide +kernel
private theorem left40 : row red true 0 2 75 40 = true := by decide +kernel
private theorem left41 : row red true 0 2 75 41 = true := by decide +kernel
private theorem left42 : row red true 0 2 75 42 = true := by decide +kernel
private theorem left43 : row red true 0 2 75 43 = true := by decide +kernel
private theorem left44 : row red true 0 2 75 44 = true := by decide +kernel
private theorem left45 : row red true 0 2 75 45 = true := by decide +kernel
private theorem left46 : row red true 0 2 75 46 = true := by decide +kernel
private theorem left47 : row red true 0 2 75 47 = true := by decide +kernel
private theorem left48 : row red true 0 2 75 48 = true := by decide +kernel
private theorem left49 : row red true 0 2 75 49 = true := by decide +kernel
private theorem left50 : row red true 0 2 75 50 = true := by decide +kernel
private theorem left51 : row red true 0 2 75 51 = true := by decide +kernel
private theorem left52 : row red true 0 2 75 52 = true := by decide +kernel
private theorem left53 : row red true 0 2 75 53 = true := by decide +kernel
private theorem left54 : row red true 0 2 75 54 = true := by decide +kernel
private theorem left55 : row red true 0 2 75 55 = true := by decide +kernel
private theorem left56 : row red true 0 2 75 56 = true := by decide +kernel
private theorem left57 : row red true 0 2 75 57 = true := by decide +kernel
private theorem left58 : row red true 0 2 75 58 = true := by decide +kernel
private theorem left59 : row red true 0 2 75 59 = true := by decide +kernel
private theorem left60 : row red true 0 2 75 60 = true := by decide +kernel
private theorem left61 : row red true 0 2 75 61 = true := by decide +kernel
private theorem left62 : row red true 0 2 75 62 = true := by decide +kernel
private theorem left63 : row red true 0 2 75 63 = true := by decide +kernel
private theorem left64 : row red true 0 2 75 64 = true := by decide +kernel
private theorem left65 : row red true 0 2 75 65 = true := by decide +kernel
private theorem left66 : row red true 0 2 75 66 = true := by decide +kernel
private theorem left67 : row red true 0 2 75 67 = true := by decide +kernel
private theorem left68 : row red true 0 2 75 68 = true := by decide +kernel
private theorem left69 : row red true 0 2 75 69 = true := by decide +kernel
private theorem left70 : row red true 0 2 75 70 = true := by decide +kernel
private theorem left71 : row red true 0 2 75 71 = true := by decide +kernel
private theorem left72 : row red true 0 2 75 72 = true := by decide +kernel
private theorem left73 : row red true 0 2 75 73 = true := by decide +kernel
private theorem left74 : row red true 0 2 75 74 = true := by decide +kernel
theorem left : Free red true 3 75 :=
  assemble (noCut _) (
    addRow left74 (
    addRow left73 (
    addRow left72 (
    addRow left71 (
    addRow left70 (
    addRow left69 (
    addRow left68 (
    addRow left67 (
    addRow left66 (
    addRow left65 (
    addRow left64 (
    addRow left63 (
    addRow left62 (
    addRow left61 (
    addRow left60 (
    addRow left59 (
    addRow left58 (
    addRow left57 (
    addRow left56 (
    addRow left55 (
    addRow left54 (
    addRow left53 (
    addRow left52 (
    addRow left51 (
    addRow left50 (
    addRow left49 (
    addRow left48 (
    addRow left47 (
    addRow left46 (
    addRow left45 (
    addRow left44 (
    addRow left43 (
    addRow left42 (
    addRow left41 (
    addRow left40 (
    addRow left39 (
    addRow left38 (
    addRow left37 (
    addRow left36 (
    addRow left35 (
    addRow left34 (
    addRow left33 (
    addRow left32 (
    addRow left31 (
    addRow left30 (
    addRow left29 (
    addRow left28 (
    addRow left27 (
    addRow left26 (
    addRow left25 (
    addRow left24 (
    addRow left23 (
    addRow left22 (
    addRow left21 (
    addRow left20 (
    addRow left19 (
    addRow left18 (
    addRow left17 (
    addRow left16 (
    addRow left15 (
    addRow left14 (
    addRow left13 (
    addRow left12 (
    addRow left11 (
    addRow left10 (
    addRow left9 (
    addRow left8 (
    addRow left7 (
    addRow left6 (
    addRow left5 (
    addRow left4 (
    addRow left3 (
    addRow left2 (
    addRow left1 (
    addRow left0 (
    rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms left
private theorem base0 : row blue false 0 6 64 0 = true := by decide +kernel
private theorem base1 : row blue false 0 6 64 1 = true := by decide +kernel
private theorem base2 : row blue false 0 6 64 2 = true := by decide +kernel
private theorem base3 : row blue false 0 6 64 3 = true := by decide +kernel
private theorem base4 : row blue false 0 6 64 4 = true := by decide +kernel
private theorem base5 : row blue false 0 6 64 5 = true := by decide +kernel
private theorem base6 : row blue false 0 6 64 6 = true := by decide +kernel
private theorem base7 : row blue false 0 6 64 7 = true := by decide +kernel
private theorem base8 : row blue false 0 6 64 8 = true := by decide +kernel
private theorem base9 : row blue false 0 6 64 9 = true := by decide +kernel
private theorem base10 : row blue false 0 6 64 10 = true := by decide +kernel
private theorem base11 : row blue false 0 6 64 11 = true := by decide +kernel
private theorem base12 : row blue false 0 6 64 12 = true := by decide +kernel
private theorem base13 : row blue false 0 6 64 13 = true := by decide +kernel
private theorem base14 : row blue false 0 6 64 14 = true := by decide +kernel
private theorem base15 : row blue false 0 6 64 15 = true := by decide +kernel
private theorem base16 : row blue false 0 6 64 16 = true := by decide +kernel
private theorem base17 : row blue false 0 6 64 17 = true := by decide +kernel
private theorem base18 : row blue false 0 6 64 18 = true := by decide +kernel
private theorem base19 : row blue false 0 6 64 19 = true := by decide +kernel
private theorem base20 : row blue false 0 6 64 20 = true := by decide +kernel
private theorem base21 : row blue false 0 6 64 21 = true := by decide +kernel
private theorem base22 : row blue false 0 6 64 22 = true := by decide +kernel
private theorem base23 : row blue false 0 6 64 23 = true := by decide +kernel
private theorem base24 : row blue false 0 6 64 24 = true := by decide +kernel
private theorem base25 : row blue false 0 6 64 25 = true := by decide +kernel
private theorem base26 : row blue false 0 6 64 26 = true := by decide +kernel
private theorem base27 : row blue false 0 6 64 27 = true := by decide +kernel
private theorem base28 : row blue false 0 6 64 28 = true := by decide +kernel
private theorem base29 : row blue false 0 6 64 29 = true := by decide +kernel
private theorem base30 : row blue false 0 6 64 30 = true := by decide +kernel
private theorem base31 : row blue false 0 6 64 31 = true := by decide +kernel
private theorem base32 : row blue false 0 6 64 32 = true := by decide +kernel
private theorem base33 : row blue false 0 6 64 33 = true := by decide +kernel
private theorem base34 : row blue false 0 6 64 34 = true := by decide +kernel
private theorem base35 : row blue false 0 6 64 35 = true := by decide +kernel
private theorem base36 : row blue false 0 6 64 36 = true := by decide +kernel
private theorem base37 : row blue false 0 6 64 37 = true := by decide +kernel
private theorem base38 : row blue false 0 6 64 38 = true := by decide +kernel
private theorem base39 : row blue false 0 6 64 39 = true := by decide +kernel
private theorem base40 : row blue false 0 6 64 40 = true := by decide +kernel
private theorem base41 : row blue false 0 6 64 41 = true := by decide +kernel
private theorem base42 : row blue false 0 6 64 42 = true := by decide +kernel
private theorem base43 : row blue false 0 6 64 43 = true := by decide +kernel
private theorem base44 : row blue false 0 6 64 44 = true := by decide +kernel
private theorem base45 : row blue false 0 6 64 45 = true := by decide +kernel
private theorem base46 : row blue false 0 6 64 46 = true := by decide +kernel
private theorem base47 : row blue false 0 6 64 47 = true := by decide +kernel
private theorem base48 : row blue false 0 6 64 48 = true := by decide +kernel
private theorem base49 : row blue false 0 6 64 49 = true := by decide +kernel
private theorem base50 : row blue false 0 6 64 50 = true := by decide +kernel
private theorem base51 : row blue false 0 6 64 51 = true := by decide +kernel
private theorem base52 : row blue false 0 6 64 52 = true := by decide +kernel
private theorem base53 : row blue false 0 6 64 53 = true := by decide +kernel
private theorem base54 : row blue false 0 6 64 54 = true := by decide +kernel
private theorem base55 : row blue false 0 6 64 55 = true := by decide +kernel
private theorem base56 : row blue false 0 6 64 56 = true := by decide +kernel
private theorem base57 : row blue false 0 6 64 57 = true := by decide +kernel
private theorem base58 : row blue false 0 6 64 58 = true := by decide +kernel
private theorem base59 : row blue false 0 6 64 59 = true := by decide +kernel
private theorem base60 : row blue false 0 6 64 60 = true := by decide +kernel
private theorem base61 : row blue false 0 6 64 61 = true := by decide +kernel
private theorem base62 : row blue false 0 6 64 62 = true := by decide +kernel
private theorem base63 : row blue false 0 6 64 63 = true := by decide +kernel
theorem base : Free blue false 7 64 :=
  assemble (noCut _) (
    addRow base63 (
    addRow base62 (
    addRow base61 (
    addRow base60 (
    addRow base59 (
    addRow base58 (
    addRow base57 (
    addRow base56 (
    addRow base55 (
    addRow base54 (
    addRow base53 (
    addRow base52 (
    addRow base51 (
    addRow base50 (
    addRow base49 (
    addRow base48 (
    addRow base47 (
    addRow base46 (
    addRow base45 (
    addRow base44 (
    addRow base43 (
    addRow base42 (
    addRow base41 (
    addRow base40 (
    addRow base39 (
    addRow base38 (
    addRow base37 (
    addRow base36 (
    addRow base35 (
    addRow base34 (
    addRow base33 (
    addRow base32 (
    addRow base31 (
    addRow base30 (
    addRow base29 (
    addRow base28 (
    addRow base27 (
    addRow base26 (
    addRow base25 (
    addRow base24 (
    addRow base23 (
    addRow base22 (
    addRow base21 (
    addRow base20 (
    addRow base19 (
    addRow base18 (
    addRow base17 (
    addRow base16 (
    addRow base15 (
    addRow base14 (
    addRow base13 (
    addRow base12 (
    addRow base11 (
    addRow base10 (
    addRow base9 (
    addRow base8 (
    addRow base7 (
    addRow base6 (
    addRow base5 (
    addRow base4 (
    addRow base3 (
    addRow base2 (
    addRow base1 (
    addRow base0 (
    rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms base
private theorem right0 : row blue false 64 8 75 0 = true := by decide +kernel
private theorem right1 : row blue false 64 8 75 1 = true := by decide +kernel
private theorem right2 : row blue false 64 8 75 2 = true := by decide +kernel
private theorem right3 : row blue false 64 8 75 3 = true := by decide +kernel
private theorem right4 : row blue false 64 8 75 4 = true := by decide +kernel
private theorem right5 : row blue false 64 8 75 5 = true := by decide +kernel
private theorem right6 : row blue false 64 8 75 6 = true := by decide +kernel
private theorem right7 : row blue false 64 8 75 7 = true := by decide +kernel
private theorem right8 : row blue false 64 8 75 8 = true := by decide +kernel
private theorem right9 : row blue false 64 8 75 9 = true := by decide +kernel
private theorem right10 : row blue false 64 8 75 10 = true := by decide +kernel
private theorem right11 : row blue false 64 8 75 11 = true := by decide +kernel
private theorem right12 : row blue false 64 8 75 12 = true := by decide +kernel
private theorem right13 : row blue false 64 8 75 13 = true := by decide +kernel
private theorem right14 : row blue false 64 8 75 14 = true := by decide +kernel
private theorem right15 : row blue false 64 8 75 15 = true := by decide +kernel
private theorem right16 : row blue false 64 8 75 16 = true := by decide +kernel
private theorem right17 : row blue false 64 8 75 17 = true := by decide +kernel
private theorem right18 : row blue false 64 8 75 18 = true := by decide +kernel
private theorem right19 : row blue false 64 8 75 19 = true := by decide +kernel
private theorem right20 : row blue false 64 8 75 20 = true := by decide +kernel
private theorem right21 : row blue false 64 8 75 21 = true := by decide +kernel
private theorem right22 : row blue false 64 8 75 22 = true := by decide +kernel
private theorem right23 : row blue false 64 8 75 23 = true := by decide +kernel
private theorem right24 : row blue false 64 8 75 24 = true := by decide +kernel
private theorem right25 : row blue false 64 8 75 25 = true := by decide +kernel
private theorem right26 : row blue false 64 8 75 26 = true := by decide +kernel
private theorem right27 : row blue false 64 8 75 27 = true := by decide +kernel
private theorem right28 : row blue false 64 8 75 28 = true := by decide +kernel
private theorem right29 : row blue false 64 8 75 29 = true := by decide +kernel
private theorem right30 : row blue false 64 8 75 30 = true := by decide +kernel
private theorem right31 : row blue false 64 8 75 31 = true := by decide +kernel
private theorem right32 : row blue false 64 8 75 32 = true := by decide +kernel
private theorem right33 : row blue false 64 8 75 33 = true := by decide +kernel
private theorem right34 : row blue false 64 8 75 34 = true := by decide +kernel
private theorem right35 : row blue false 64 8 75 35 = true := by decide +kernel
private theorem right36 : row blue false 64 8 75 36 = true := by decide +kernel
private theorem right37 : row blue false 64 8 75 37 = true := by decide +kernel
private theorem right38 : row blue false 64 8 75 38 = true := by decide +kernel
private theorem right39 : row blue false 64 8 75 39 = true := by decide +kernel
private theorem right40 : row blue false 64 8 75 40 = true := by decide +kernel
private theorem right41 : row blue false 64 8 75 41 = true := by decide +kernel
private theorem right42 : row blue false 64 8 75 42 = true := by decide +kernel
private theorem right43 : row blue false 64 8 75 43 = true := by decide +kernel
private theorem right44 : row blue false 64 8 75 44 = true := by decide +kernel
private theorem right45 : row blue false 64 8 75 45 = true := by decide +kernel
private theorem right46 : row blue false 64 8 75 46 = true := by decide +kernel
private theorem right47 : row blue false 64 8 75 47 = true := by decide +kernel
private theorem right48 : row blue false 64 8 75 48 = true := by decide +kernel
private theorem right49 : row blue false 64 8 75 49 = true := by decide +kernel
private theorem right50 : row blue false 64 8 75 50 = true := by decide +kernel
private theorem right51 : row blue false 64 8 75 51 = true := by decide +kernel
private theorem right52 : row blue false 64 8 75 52 = true := by decide +kernel
private theorem right53 : row blue false 64 8 75 53 = true := by decide +kernel
private theorem right54 : row blue false 64 8 75 54 = true := by decide +kernel
private theorem right55 : row blue false 64 8 75 55 = true := by decide +kernel
private theorem right56 : row blue false 64 8 75 56 = true := by decide +kernel
private theorem right57 : row blue false 64 8 75 57 = true := by decide +kernel
private theorem right58 : row blue false 64 8 75 58 = true := by decide +kernel
private theorem right59 : row blue false 64 8 75 59 = true := by decide +kernel
private theorem right60 : row blue false 64 8 75 60 = true := by decide +kernel
private theorem right61 : row blue false 64 8 75 61 = true := by decide +kernel
private theorem right62 : row blue false 64 8 75 62 = true := by decide +kernel
private theorem right63 : row blue false 64 8 75 63 = true := by decide +kernel
private theorem right64 : row blue false 64 8 75 64 = true := by decide +kernel
private theorem right65 : row blue false 64 8 75 65 = true := by decide +kernel
private theorem right66 : row blue false 64 8 75 66 = true := by decide +kernel
private theorem right67 : row blue false 64 8 75 67 = true := by decide +kernel
private theorem right68 : row blue false 64 8 75 68 = true := by decide +kernel
private theorem right69 : row blue false 64 8 75 69 = true := by decide +kernel
private theorem right70 : row blue false 64 8 75 70 = true := by decide +kernel
private theorem right71 : row blue false 64 8 75 71 = true := by decide +kernel
private theorem right72 : row blue false 64 8 75 72 = true := by decide +kernel
private theorem right73 : row blue false 64 8 75 73 = true := by decide +kernel
private theorem right74 : row blue false 64 8 75 74 = true := by decide +kernel
theorem right : Free blue false 9 75 :=
  assemble (makeCut base) (
    addRow right74 (
    addRow right73 (
    addRow right72 (
    addRow right71 (
    addRow right70 (
    addRow right69 (
    addRow right68 (
    addRow right67 (
    addRow right66 (
    addRow right65 (
    addRow right64 (
    addRow right63 (
    addRow right62 (
    addRow right61 (
    addRow right60 (
    addRow right59 (
    addRow right58 (
    addRow right57 (
    addRow right56 (
    addRow right55 (
    addRow right54 (
    addRow right53 (
    addRow right52 (
    addRow right51 (
    addRow right50 (
    addRow right49 (
    addRow right48 (
    addRow right47 (
    addRow right46 (
    addRow right45 (
    addRow right44 (
    addRow right43 (
    addRow right42 (
    addRow right41 (
    addRow right40 (
    addRow right39 (
    addRow right38 (
    addRow right37 (
    addRow right36 (
    addRow right35 (
    addRow right34 (
    addRow right33 (
    addRow right32 (
    addRow right31 (
    addRow right30 (
    addRow right29 (
    addRow right28 (
    addRow right27 (
    addRow right26 (
    addRow right25 (
    addRow right24 (
    addRow right23 (
    addRow right22 (
    addRow right21 (
    addRow right20 (
    addRow right19 (
    addRow right18 (
    addRow right17 (
    addRow right16 (
    addRow right15 (
    addRow right14 (
    addRow right13 (
    addRow right12 (
    addRow right11 (
    addRow right10 (
    addRow right9 (
    addRow right8 (
    addRow right7 (
    addRow right6 (
    addRow right5 (
    addRow right4 (
    addRow right3 (
    addRow right2 (
    addRow right1 (
    addRow right0 (
    rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms right
end K9
