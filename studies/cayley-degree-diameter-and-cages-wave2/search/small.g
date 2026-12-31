LoadPackage("smallgrp");;
o:=OutputTextUser();;
SetPrintFormattingStatus(o,false);;
emit:=function(n,k)
 local g,L,s,a,v,u;
 g:=SmallGroup(n,k);
 if IsAbelian(g) then return;fi;
 L:=AsSSortedList(g);
 s:=GeneratorsOfGroup(g);
 if L[1]<>One(g) then Error("index");fi;
 PrintTo(o,"SG",n,"_",k," ",n," ",Length(s)," ",n,"\n");
 for a in s do
   v:=List(L,u->PositionSorted(L,u*a)-1);
   PrintTo(o,JoinStringsWithSeparator(List(v,String)," "),"\n");
 od;
end;;
for n in rng do
 if n in [512,1024] then continue;fi;
 for k in [1..Minimum(NumberSmallGroups(n),cap)] do emit(n,k);od;
od;
QUIT;
