# Supply lo, hi globals e.g. gap -q -b -A -c 'lo:=337;;hi:=360;;Read("smallgroups.g");QUIT;'
LoadPackage("smallgrp");;
out := OutputTextUser();;
SetPrintFormattingStatus(out,false);;
writegroup := function(n,i)
    local g,s,els,v,y,x;
    g:=SmallGroup(n,i);
    if IsAbelian(g) then return; fi;
    els:=AsSSortedList(g);
    if els[1]<>One(g) then Error("identity"); fi;
    s:=GeneratorsOfGroup(g);
    PrintTo(out,n," ",i," ",Length(s),"\n");
    for x in s do
        v:=List(els,y->PositionSorted(els,y*x)-1);
        PrintTo(out,JoinStringsWithSeparator(List(v,String)," "),"\n");
    od;
end;;
for n in [lo..hi] do
    for i in [1..NumberSmallGroups(n)] do
        writegroup(n,i);
    od;
od;
