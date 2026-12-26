SetInfoLevel(InfoWarning,0);
F:=FreeGroup("a","b","c");a:=F.1;b:=F.2;c:=F.3;r:=b*c;t:=a*c;
out:=OutputTextFile("face_any_family.txt",false);SetPrintFormattingStatus(out,false);
for z in [[2,2,(r^-1*t)^3],[4,2,(r*t)^3],[4,4,(r*t^2)^2],[4,4,(r*t^2)^3],[3,2,(r*t)^3],[4,6,(r*t^2)^2],[3,4,(r*t)^4]] do
 G:=F/[a^2,b^2,c^2,(a*b)^3,r^z[1],t^z[2],z[3]];
 T:=CosetTableFromGensAndRels(FreeGeneratorsOfFpGroup(G),RelatorsOfFpGroup(G),[]);
 g:=List(T{[1,3,5]},PermList);R:=g[2]*g[3];S:=g[1]*g[3];P:=Group(R,S);H:=Subgroup(P,[R,S^2]);
 cs:=RightCosets(P,H);n:=Length(cs);f:=x->List(cs,y->Position(cs,y*x));
 cc:=List(cs,y->Position(cs,H*(Representative(y)^g[3])));
 AppendTo(out,z[1]," ",z[2]," ",Size(Group(g))," ",n," ",Position(cs,H*One(P)),"\n");
 for x in [f(R),f(S),cc] do AppendTo(out,JoinStringsWithSeparator(List(x,String)," "),"\n");od;
od;CloseStream(out);QUIT;
