import Search
open Check
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace J58
def j58 : Nat := 64467526105306897065280508838383441746206015334745207734234817975257585977585719476943347393313329056218780039075471512609428241188630489890961876500068186585257244132613586612439546763688049986515450314478121859271893108856833427367964647505735986592901379607103705346203336648152474637956062109356765208804934737850063292239304517326237316497524248174719377066508511088271367141188811109130213417795542396569882689548613286324353052427305843340603793927596282507456059978469822081983926018932448568969176883791262725127155958270655275779524018265306603625517396220282477426938886594387454965583745026163182794732909273326663628561261113954342167672114509411329616429059709966669012035242071235031399043436564936860971760737757896489926888946341058139062054213757409368398430935932438312683138221375743271719769373816454733861415129730569945027889173259584305993917466852335666896816619189651390723578799484344865647635578106689473867549292670925377760868523491412701257584891268417351788967600424746477769652348514069151278585187771098635325996878530066890606904183680670953012854648417552106006953784940358737659084125401067392239210564175703442774562924858423137457122361261525973362820655170629256398410878555353707912013769634195909650438277472160821691625068805208781121799054407702471207001302126265346

def red := adj 66 j58
def blue := nonedge 66 j58
theorem valid : reflected 66 j58 = true := by decide +kernel
private theorem left0 : row red true 0 2 66 0 = true := by decide +kernel
private theorem left1 : row red true 0 2 66 1 = true := by decide +kernel
private theorem left2 : row red true 0 2 66 2 = true := by decide +kernel
private theorem left3 : row red true 0 2 66 3 = true := by decide +kernel
private theorem left4 : row red true 0 2 66 4 = true := by decide +kernel
private theorem left5 : row red true 0 2 66 5 = true := by decide +kernel
private theorem left6 : row red true 0 2 66 6 = true := by decide +kernel
private theorem left7 : row red true 0 2 66 7 = true := by decide +kernel
private theorem left8 : row red true 0 2 66 8 = true := by decide +kernel
private theorem left9 : row red true 0 2 66 9 = true := by decide +kernel
private theorem left10 : row red true 0 2 66 10 = true := by decide +kernel
private theorem left11 : row red true 0 2 66 11 = true := by decide +kernel
private theorem left12 : row red true 0 2 66 12 = true := by decide +kernel
private theorem left13 : row red true 0 2 66 13 = true := by decide +kernel
private theorem left14 : row red true 0 2 66 14 = true := by decide +kernel
private theorem left15 : row red true 0 2 66 15 = true := by decide +kernel
private theorem left16 : row red true 0 2 66 16 = true := by decide +kernel
private theorem left17 : row red true 0 2 66 17 = true := by decide +kernel
private theorem left18 : row red true 0 2 66 18 = true := by decide +kernel
private theorem left19 : row red true 0 2 66 19 = true := by decide +kernel
private theorem left20 : row red true 0 2 66 20 = true := by decide +kernel
private theorem left21 : row red true 0 2 66 21 = true := by decide +kernel
private theorem left22 : row red true 0 2 66 22 = true := by decide +kernel
private theorem left23 : row red true 0 2 66 23 = true := by decide +kernel
private theorem left24 : row red true 0 2 66 24 = true := by decide +kernel
private theorem left25 : row red true 0 2 66 25 = true := by decide +kernel
private theorem left26 : row red true 0 2 66 26 = true := by decide +kernel
private theorem left27 : row red true 0 2 66 27 = true := by decide +kernel
private theorem left28 : row red true 0 2 66 28 = true := by decide +kernel
private theorem left29 : row red true 0 2 66 29 = true := by decide +kernel
private theorem left30 : row red true 0 2 66 30 = true := by decide +kernel
private theorem left31 : row red true 0 2 66 31 = true := by decide +kernel
private theorem left32 : row red true 0 2 66 32 = true := by decide +kernel
private theorem left33 : row red true 0 2 66 33 = true := by decide +kernel
private theorem left34 : row red true 0 2 66 34 = true := by decide +kernel
private theorem left35 : row red true 0 2 66 35 = true := by decide +kernel
private theorem left36 : row red true 0 2 66 36 = true := by decide +kernel
private theorem left37 : row red true 0 2 66 37 = true := by decide +kernel
private theorem left38 : row red true 0 2 66 38 = true := by decide +kernel
private theorem left39 : row red true 0 2 66 39 = true := by decide +kernel
private theorem left40 : row red true 0 2 66 40 = true := by decide +kernel
private theorem left41 : row red true 0 2 66 41 = true := by decide +kernel
private theorem left42 : row red true 0 2 66 42 = true := by decide +kernel
private theorem left43 : row red true 0 2 66 43 = true := by decide +kernel
private theorem left44 : row red true 0 2 66 44 = true := by decide +kernel
private theorem left45 : row red true 0 2 66 45 = true := by decide +kernel
private theorem left46 : row red true 0 2 66 46 = true := by decide +kernel
private theorem left47 : row red true 0 2 66 47 = true := by decide +kernel
private theorem left48 : row red true 0 2 66 48 = true := by decide +kernel
private theorem left49 : row red true 0 2 66 49 = true := by decide +kernel
private theorem left50 : row red true 0 2 66 50 = true := by decide +kernel
private theorem left51 : row red true 0 2 66 51 = true := by decide +kernel
private theorem left52 : row red true 0 2 66 52 = true := by decide +kernel
private theorem left53 : row red true 0 2 66 53 = true := by decide +kernel
private theorem left54 : row red true 0 2 66 54 = true := by decide +kernel
private theorem left55 : row red true 0 2 66 55 = true := by decide +kernel
private theorem left56 : row red true 0 2 66 56 = true := by decide +kernel
private theorem left57 : row red true 0 2 66 57 = true := by decide +kernel
private theorem left58 : row red true 0 2 66 58 = true := by decide +kernel
private theorem left59 : row red true 0 2 66 59 = true := by decide +kernel
private theorem left60 : row red true 0 2 66 60 = true := by decide +kernel
private theorem left61 : row red true 0 2 66 61 = true := by decide +kernel
private theorem left62 : row red true 0 2 66 62 = true := by decide +kernel
private theorem left63 : row red true 0 2 66 63 = true := by decide +kernel
private theorem left64 : row red true 0 2 66 64 = true := by decide +kernel
private theorem left65 : row red true 0 2 66 65 = true := by decide +kernel
theorem left : Free red true 3 66 :=
  assemble (noCut _) (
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
    rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms left
private theorem right0 : row blue true 0 5 66 0 = true := by decide +kernel
private theorem right1 : row blue true 0 5 66 1 = true := by decide +kernel
private theorem right2 : row blue true 0 5 66 2 = true := by decide +kernel
private theorem right3 : row blue true 0 5 66 3 = true := by decide +kernel
private theorem right4 : row blue true 0 5 66 4 = true := by decide +kernel
private theorem right5 : row blue true 0 5 66 5 = true := by decide +kernel
private theorem right6 : row blue true 0 5 66 6 = true := by decide +kernel
private theorem right7 : row blue true 0 5 66 7 = true := by decide +kernel
private theorem right8 : row blue true 0 5 66 8 = true := by decide +kernel
private theorem right9 : row blue true 0 5 66 9 = true := by decide +kernel
private theorem right10 : row blue true 0 5 66 10 = true := by decide +kernel
private theorem right11 : row blue true 0 5 66 11 = true := by decide +kernel
private theorem right12 : row blue true 0 5 66 12 = true := by decide +kernel
private theorem right13 : row blue true 0 5 66 13 = true := by decide +kernel
private theorem right14 : row blue true 0 5 66 14 = true := by decide +kernel
private theorem right15 : row blue true 0 5 66 15 = true := by decide +kernel
private theorem right16 : row blue true 0 5 66 16 = true := by decide +kernel
private theorem right17 : row blue true 0 5 66 17 = true := by decide +kernel
private theorem right18 : row blue true 0 5 66 18 = true := by decide +kernel
private theorem right19 : row blue true 0 5 66 19 = true := by decide +kernel
private theorem right20 : row blue true 0 5 66 20 = true := by decide +kernel
private theorem right21 : row blue true 0 5 66 21 = true := by decide +kernel
private theorem right22 : row blue true 0 5 66 22 = true := by decide +kernel
private theorem right23 : row blue true 0 5 66 23 = true := by decide +kernel
private theorem right24 : row blue true 0 5 66 24 = true := by decide +kernel
private theorem right25 : row blue true 0 5 66 25 = true := by decide +kernel
private theorem right26 : row blue true 0 5 66 26 = true := by decide +kernel
private theorem right27 : row blue true 0 5 66 27 = true := by decide +kernel
private theorem right28 : row blue true 0 5 66 28 = true := by decide +kernel
private theorem right29 : row blue true 0 5 66 29 = true := by decide +kernel
private theorem right30 : row blue true 0 5 66 30 = true := by decide +kernel
private theorem right31 : row blue true 0 5 66 31 = true := by decide +kernel
private theorem right32 : row blue true 0 5 66 32 = true := by decide +kernel
private theorem right33 : row blue true 0 5 66 33 = true := by decide +kernel
private theorem right34 : row blue true 0 5 66 34 = true := by decide +kernel
private theorem right35 : row blue true 0 5 66 35 = true := by decide +kernel
private theorem right36 : row blue true 0 5 66 36 = true := by decide +kernel
private theorem right37 : row blue true 0 5 66 37 = true := by decide +kernel
private theorem right38 : row blue true 0 5 66 38 = true := by decide +kernel
private theorem right39 : row blue true 0 5 66 39 = true := by decide +kernel
private theorem right40 : row blue true 0 5 66 40 = true := by decide +kernel
private theorem right41 : row blue true 0 5 66 41 = true := by decide +kernel
private theorem right42 : row blue true 0 5 66 42 = true := by decide +kernel
private theorem right43 : row blue true 0 5 66 43 = true := by decide +kernel
private theorem right44 : row blue true 0 5 66 44 = true := by decide +kernel
private theorem right45 : row blue true 0 5 66 45 = true := by decide +kernel
private theorem right46 : row blue true 0 5 66 46 = true := by decide +kernel
private theorem right47 : row blue true 0 5 66 47 = true := by decide +kernel
private theorem right48 : row blue true 0 5 66 48 = true := by decide +kernel
private theorem right49 : row blue true 0 5 66 49 = true := by decide +kernel
private theorem right50 : row blue true 0 5 66 50 = true := by decide +kernel
private theorem right51 : row blue true 0 5 66 51 = true := by decide +kernel
private theorem right52 : row blue true 0 5 66 52 = true := by decide +kernel
private theorem right53 : row blue true 0 5 66 53 = true := by decide +kernel
private theorem right54 : row blue true 0 5 66 54 = true := by decide +kernel
private theorem right55 : row blue true 0 5 66 55 = true := by decide +kernel
private theorem right56 : row blue true 0 5 66 56 = true := by decide +kernel
private theorem right57 : row blue true 0 5 66 57 = true := by decide +kernel
private theorem right58 : row blue true 0 5 66 58 = true := by decide +kernel
private theorem right59 : row blue true 0 5 66 59 = true := by decide +kernel
private theorem right60 : row blue true 0 5 66 60 = true := by decide +kernel
private theorem right61 : row blue true 0 5 66 61 = true := by decide +kernel
private theorem right62 : row blue true 0 5 66 62 = true := by decide +kernel
private theorem right63 : row blue true 0 5 66 63 = true := by decide +kernel
private theorem right64 : row blue true 0 5 66 64 = true := by decide +kernel
private theorem right65 : row blue true 0 5 66 65 = true := by decide +kernel
theorem right : Free blue true 6 66 :=
  assemble (noCut _) (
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
    rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms right
end J58
