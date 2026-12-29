LoadPackage("smallgrp");;
encode:=function(n,k,indices)
 local g,s,e,x,a,y,p,im,t,f,r;
 g:=SmallGroup(n,k);
 s:=GeneratorsOfGroup(g);
 e:=[One(g)];
 for x in e do
   for a in s do
     y:=a*x;
     if not y in e then Add(e,y); fi;
   od;
 od;
 f:=IsomorphismPermGroup(g);
 r:=SmallerDegreePermutationRepresentation(Image(f));
 Print(StructureDescription(g)," ",LargestMovedPoint(Image(r)),"\n");
 p:=LargestMovedPoint(Image(r));
 for t in indices do
   im:=Image(r,Image(f,e[t+1]));
   Print(List([1..p],a->a^im-1),"\n");
 od;
end;;
encode(300,22,[83,134,74,233,265,84,254,286,174]);;
QUIT;
