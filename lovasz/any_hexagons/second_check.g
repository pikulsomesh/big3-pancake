f:=FreeGroup("a","b","c");a:=f.1;b:=f.2;c:=f.3;
for p in [["L1",a*b*c*b*a*c],["L2",a*b*c*a*c*b*a*c],["L3b",a*b*c*a*b*a*c*b*a*c],["L3c",a*b*c*a*c*a*c*b*a*c]] do
g:=f/[a^2,b^2,c^2,(a*b)^3,p[2]];h:=Subgroup(g,[g.2,g.3]);t:=CosetTable(g,h);
Print(p[1]," index ",Length(t[1])," rows ",Length(t)," perm image size ",Size(Group(List([1,3,5],i->PermList(t[i]))))," abelianization ",AbelianInvariants(g),"\n");od;
QUIT;
