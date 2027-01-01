# All quotients of order <= NN of <a,b,c | a^2, b^2, c^2, (ab)^(2k), c(ab)^2c = (ab)^(2u)> with |ab| = 2k.
# Writes groups_k_u.txt, one group per line: order, then a, b, c as permutations of 1..order (coset tables).
# Usage: gap -q -c 'k:=4;u:=1;NN:=200;' groups.g       (needs the package LINS)
LoadPackage("lins");
F:=FreeGroup("a","b","c");a:=F.1;b:=F.2;c:=F.3;
Q:=F/[a^2,b^2,c^2,(a*b)^(2*k),c*(a*b)^2*c*(a*b)^(-2*u)];
L:=List(LowIndexNormalSubgroupsSearchForAll(Q,NN));
OUT:=Concatenation("groups_",String(k),"_",String(u mod k),".txt");
PrintTo(OUT,"");ST:=OutputTextFile(OUT,false);SetPrintFormattingStatus(ST,false);
cnt:=0;
for r in L do H:=Grp(r);n:=Index(Q,H);if n>1 then ct:=CosetTable(Q,H);
 t:=[ct[1],ct[3],ct[5]];          # rows: a, a^-1, b, b^-1, c, c^-1
 x:=1;o:=0;repeat x:=t[2][t[1][x]];o:=o+1;until x=1;
 if o=2*k and t[3][1]<>1 and t[1][1]<>1 and t[2][1]<>1 and t[1][1]<>t[3][1] and t[2][1]<>t[3][1] then
  cnt:=cnt+1;AppendTo(ST,n," ",JoinStringsWithSeparator(List(Concatenation(t),String)," "),"\n");fi;
fi;od;
Print("k=",k," u=",u," kept ",cnt," of ",Length(L),"\n");
QUIT;
