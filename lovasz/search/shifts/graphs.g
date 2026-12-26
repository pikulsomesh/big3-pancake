# n set by command line; prints graphs: n, tid, |G|, edges for unions of 1 class (with inverses) of fixed point free elements generating a transitive group
run:=function(n,maxo)
 local t,G,cl,c,r,S,E,x,s,H,f,N;
 f:=OutputTextFile(Concatenation("/tmp/sh/out_",String(n)),false); SetPrintFormattingStatus(f,false);
 for t in [1..NrTransitiveGroups(n)] do
  G:=TransitiveGroup(n,t);
  if Size(G)>n and Size(G)<=maxo then
   for c in ConjugacyClasses(G) do r:=Representative(c);
    if NrMovedPoints(r)=n and Size(c)>1 then
     N:=NormalClosure(G,Subgroup(G,[r]));
     if IsTransitive(N,[1..n]) then
      S:=AsList(c); E:=Set(S,s->1^s); UniteSet(E,Set(S,s->1^(s^-1)));
      if Length(E)<=n/2 then
        AppendTo(f,n," ",t," ",Size(G)," ",Order(r)," ",Size(N)," ",Length(E)," ",
          JoinStringsWithSeparator(List(Orbits(G,List(E,e->Set([1,e])),OnSets),o->JoinStringsWithSeparator(List(o,p->Concatenation(String(p[1]),"-",String(p[2]))),",")),","),"\n");
      fi; fi; fi; od; fi; od; CloseStream(f); end;
