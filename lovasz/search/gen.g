SetPrintFormattingStatus("*stdout*",false); LoadPackage("primgrp"); LoadPackage("atlasrep");
em:=function(nm,g,l,t) local d,i; d:=LargestMovedPoint(g); Print("C ",nm," ",d," ",Length(l)); for i in [1..Length(l)] do Print(" ",t[i]); Print(" ",JoinStringsWithSeparator(List([1..d],j->j^l[i])," ")); od; Print("\n"); end;
inv:=function(g) local x; repeat x:=PseudoRandom(g); until Order(x) mod 2=0; return x^(Order(x)/2); end;
fam:=function(nm,g,r) local s,k,x,a,b,c,o; s:=Size(g); if LargestMovedPoint(g)>250 then return; fi;
 k:=0; o:=0; while k<r and o<3000 do o:=o+1; a:=inv(g);b:=inv(g);c:=inv(g); if a<>b and b<>c and a<>c and Size(Group(a,b,c))=s then em(Concatenation(nm,"_3inv"),g,[a,b,c],[2,2,2]); k:=k+1; fi; od;
 k:=0; o:=0; while k<r and o<400 do o:=o+1; x:=PseudoRandom(g);c:=inv(g); if Order(x)>2 and Size(Group(x,c))=s then em(Concatenation(nm,"_x",String(Order(x))),g,[x,c],[0,2]); k:=k+1; fi; od;
 k:=0; o:=0; while k<r and o<2000 do o:=o+1; x:=PseudoRandom(g); if Order(x) mod 3=0 then x:=x^(Order(x)/3); c:=inv(g); if Size(Group(x,c))=s then em(Concatenation(nm,"_23"),g,[x,c],[0,2]); k:=k+1; fi; fi; od; end;
