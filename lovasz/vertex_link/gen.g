# low index subgroups of [3,m], print perms a b r of coset actions
# usage: gap -q  with m,maxidx set
F:=FreeGroup("a","b","r");;a:=F.1;;b:=F.2;;r:=F.3;;
G:=F/[a^2,b^2,r^2,(a*b)^3,(a*r)^2,(b*r)^M];;
seen:=[];;
for H in LowIndexSubgroupsFpGroup(G,TrivialSubgroup(G),IDX) do
  if Index(G,H)>2 then
  h:=FactorCosetAction(G,H);
  p:=List(GeneratorsOfGroup(G),x->Image(h,x));
  if Order(p[2]*p[3])=M and p[1]<>p[3] then
    n:=Index(G,H); s:=Size(Group(p));
    if s<=LIM then
    Print(M," ",n," ");
    for q in p do for i in [1..n] do Print(i^q-1," "); od; od; Print("\n");
    fi;
  fi;fi;
od;
QUIT;
