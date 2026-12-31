LoadPackage("smallgrp");;
g:=SmallGroup(648,279);;
p:=Pcgs(g);;
s:=[p[1],p[1]*p[2]*p[7],p[1]*p[5]^2*p[6]*p[7],p[2]*p[3]^2,p[2]^2*p[3]*p[4]^2*p[5]];;
f:=IsomorphismPermGroup(g);;
r:=SmallerDegreePermutationRepresentation(Image(f));;
n:=LargestMovedPoint(Image(r));;
o:=OutputTextUser();;
SetPrintFormattingStatus(o,false);;
x:=();;
for a in s do
 x:=Image(r,Image(f,a));;
 PrintTo(o,List([1..n],i->i^x-1),"\n");;
od;
QUIT;
