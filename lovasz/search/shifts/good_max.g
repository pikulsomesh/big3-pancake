Read("stuck.g"); tot:=0;; bad:=0;;
# matching: fixed points -> nontrivial orbits with capacities
FIT:=function(adj,cap) local own,try,seen,a;
 own:=List(cap,c->[]);
 try:=function(a) local o,b; for o in adj[a] do if not seen[o] then seen[o]:=true;
   if Length(own[o])<cap[o] then Add(own[o],a); return true; fi;
   for b in ShallowCopy(own[o]) do if try(b) then own[o]:=Filtered(own[o],z->z<>b); Add(own[o],a); return true; fi; od; fi; od; return false; end;
 for a in [1..Length(adj)] do seen:=List(cap,c->false); if not try(a) then return false; fi; od; return true; end;
# starts from which the big orbits have a Hamilton path leaving room for the fixed points
STARTS:=function(big,adj,fadj) local k,go,cnt,i,res;
 k:=Length(big); res:=[];
 for i in [1..k] do cnt:=0;
  go:=function(p) local j,cap,q; cnt:=cnt+1; if cnt>3000 then return false; fi;
   if Length(p)=k then cap:=List(big,Length); for q in [1..k] do cap[p[q]]:=cap[p[q]]-2; od; # first: next + given edge; inner: two neighbours
     if k=1 then cap[1]:=cap[1]+1; else cap[p[k]]:=cap[p[k]]+1; fi; return FIT(fadj,cap); fi;
   for j in Difference(adj[p[Length(p)]],p) do if go(Concatenation(p,[j])) then return true; fi; od; return false; end;
  if go([i]) then Add(res,i); fi; od; return res; end;
COVER:=function(G,S,n) local ismax,K,reps,orbl,lab,lbl,need,got,Hs,todo,H,T,s,L,orbs,big,num,fx,i,x,adj,fadj,st,w;
 K:=Stabilizer(G,1); orbl:=Orbits(K,[1..n]); lab:=[]; for i in [1..Length(orbl)] do for x in orbl[i] do lab[x]:=i; od; od;
 lbl:=function(x,y) return lab[y^(RepresentativeAction(G,x,1))]; end;
 need:=Set(Filtered(Set(S,q->1^q),x->x<>1),x->lab[x]); got:=[];
 Hs:=[Subgroup(G,[S[1]])]; todo:=[Hs[1]];
 while todo<>[] do H:=Remove(todo,1);
  T:=Filtered(S,t->t in H); orbs:=Orbits(H,[1..n]); big:=Filtered(orbs,o->Length(o)>1); fx:=Concatenation(Filtered(orbs,o->Length(o)=1));
  num:=[]; for i in [1..Length(big)] do for x in big[i] do num[x]:=i; od; od; for x in fx do num[x]:=0; od;
  adj:=List([1..Length(big)],i->Difference(Set(S,q->num[big[i][1]^q]),[0,i])); fadj:=List(fx,a->Difference(Set(S,q->num[a^q]),[0]));
  ismax:=ForAll(S,s->s in H or Size(ClosureGroup(H,s))=Size(G)); if ismax then tot:=tot+1; fi;
 if ismax and [] in fadj then bad:=bad+1; fi;
 if ismax and not [] in fadj then
  st:=STARTS(big,adj,fadj); if st=[] then bad:=bad+1; if Length(big)>0 then Print("BAD n=",n," |G|=",Size(G)," |H|=",Size(H)," big ",List(big,Length)," fixed ",Length(fx),"\n"); fi; fi;
  for i in st do for s in SmallGeneratingSet(H){[]} do od; for w in T do for x in big[i] do if x^w<>x then AddSet(got,lbl(x,x^w)); fi; od; od; od; fi;
  for s in S do if not s in H then L:=ClosureGroup(H,s); if Size(L)<Size(G) and Length(Hs)<120 and not L in Hs then Add(Hs,L); Add(todo,L); fi; fi; od; od;
 return [Difference(need,got),Length(Hs),got]; end;
runp:=function(n,maxo,maxs) local t,G,c,r,S,ok,no,part,res;
 ok:=0;no:=0;part:=0;
 for t in [1..NrTransitiveGroups(n)] do G:=TransitiveGroup(n,t); if Size(G)<=maxo then
  for c in ConjugacyClasses(G) do r:=Representative(c);
   if r<>() and NrMovedPoints(r)<n and Size(c)<=maxs and Size(NormalClosure(G,Subgroup(G,[r])))=Size(G) then
    S:=Union(AsSet(c),Set(c,z->z^-1));
    if isbase(G,S,n) then res:=COVER(G,S,n); if res[1]=[] then ok:=ok+1; else if res[3]=[] then no:=no+1; else part:=part+1; fi;
      Print("MISS n=",n," t=",t," |G|=",Size(G)," ord=",Order(r)," cls=",Size(c)," fix=",n-NrMovedPoints(r)," val=",Length(Difference(Set(S,q->1^q),[1]))," missing ",res[1]," got ",res[3]," tried ",res[2],"\n"); fi; fi;
   fi; od; fi; od;
 Print("n=",n," all edges ",ok," some ",part," none ",no," maximal subgroups ",tot," useless ",bad,"\n"); end;
