LoadPackage("transgrp");;
run:=function(lo,hi,maxo,file)
 local n,i,G,K,orbs,orbOf,trans,cls,cs,c,s,p,N,sets,g,k,j,T,m,o,seen,key,fix,ncl,l,reps,gens;
 for n in [lo..hi] do seen:=[];
 for i in [1..NrTransitiveGroups(n)] do G:=TransitiveGroup(n,i);
  if Size(G)>maxo then continue; fi;
  K:=Stabilizer(G,1); orbs:=Orbits(K,[1..n]); orbOf:=List([1..n],x->PositionProperty(orbs,o->x in o));
  trans:=List([1..n],p->RepresentativeAction(G,p,1));
  cs:=[];
  for c in ConjugacyClasses(G) do s:=Representative(c); if s=() then continue; fi;
   N:=[]; fix:=false;
   for p in [1..n] do if p^s=p then fix:=true; else AddSet(N,orbOf[(p^s)^trans[p]]); AddSet(N,orbOf[(p/s)^trans[p]]);fi; od;
   Add(cs,[N,NormalClosure(G,Subgroup(G,[s])),fix]); od;
  sets:=[];
  for j in [1..Length(cs)] do
   if Size(cs[j][2])=Size(G) then if cs[j][3] then AddSet(sets,cs[j][1]); fi;
   else for k in [j+1..Length(cs)] do if Size(cs[k][2])<Size(G) and (cs[j][3] or cs[k][3]) and Size(ClosureGroup(cs[j][2],cs[k][2]))=Size(G) then AddSet(sets,Union(cs[j][1],cs[k][1])); fi; od; fi; od;
  # keep all sets, dedupe by degree complete
  for N in sets do T:=Union(List(N,x->orbs[x]));
   if Length(T)>2 and Length(T)<=n/2 then
    # adjacency lists
    m:=List([1..n],p->Set(OnTuples(T,trans[p]^-1)));
    if not m in seen then AddSet(seen,m);
    AppendTo(file,n," ",i," ",Size(G)," ",Length(T));
    for p in m do for o in p do AppendTo(file," ",o-1);od;od; AppendTo(file,"\n"); fi;fi; od;
 od; od; end;
