Read("stuck.g");
# pairs [i,j] of orbits, with s x in orbit j for some x in orbit i, that are not stuck; are all orbits reachable from every root?
REACH:=function(H,SH,SK,s,n)
 local orbs,num,i,x,M,m,arcs,p,j,nb,R,todo,k,ok;
 orbs:=Orbits(H,[1..n]); num:=[]; for i in [1..Length(orbs)] do for x in orbs[i] do num[x]:=i; od; od;
 if Length(orbs)=2 then return "two"; fi;
 M:=List([1..n],x->List(SH,r->x^r<>x)); m:=List(M,SizeBlist); arcs:=[];
 for p in Set([1..n],x->[num[x],num[x^s]]) do i:=p[1]; j:=p[2]; if i<>j then
   ok:=true;
   if Length(orbs[j])>=2 and m[orbs[j][1]]<m[orbs[i][1]] then x:=orbs[i][1]; nb:=Filtered(Set(SK,q->x^q),w->num[w]=j);
     if ForAll(nb,w->IsSubsetBlist(M[x],M[w])) then ok:=false; fi; fi;
   if ok then Add(arcs,p); fi; fi; od;
 for k in [1..Length(orbs)] do R:=[k]; for i in R do for p in arcs do if p[1]=i and not p[2] in R then Add(R,p[2]); fi; od; od;
  if Length(R)<Length(orbs) then return false; fi; od;
 return "reach"; end;
one:=function(n,t,cls,ord)
 local G,c,S,Hs,todo,H,SH,s,L,a,got;
 G:=TransitiveGroup(n,t);
 for c in ConjugacyClasses(G) do if Size(c)=cls and Order(Representative(c))=ord and NrMovedPoints(Representative(c))<n then
  S:=Union(AsSet(c),Set(c,z->z^-1)); if isbase(G,S,n) and top(G,S,n)="NO" then
  Hs:=[Subgroup(G,[S[1]])]; todo:=[Hs[1]]; got:=[];
  while todo<>[] do H:=Remove(todo,1); SH:=Filtered(S,x->x in H);
   for s in S do if not s in H then L:=ClosureGroup(H,s);
    if IsTransitive(L,[1..n]) then a:=REACH(H,SH,S,s,n); if a<>false then AddSet(got,[Size(H),SortedList(List(Orbits(H,[1..n]),Length)),a]); fi;
    elif not L in Hs then Add(Hs,L); Add(todo,L); fi; fi; od; od;
  Print(n," ",t," ",StructureDescription(G)," cls ",cls,": ",got,"\n"); fi; fi; od; end;
