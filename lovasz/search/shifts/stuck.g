# Is there always a chain of subgroups that avoids stuck pairs?
LIM:=400;;
STUCK:=function(H,SH,SK,s,n)
  local orbs,o,M,m,num,i,j,x,y,w,bad,pairs,p,nb,ok;
  orbs:=Orbits(H,[1..n]); num:=[]; for i in [1..Length(orbs)] do for x in orbs[i] do num[x]:=i; od; od;
  M:=List([1..n],x->List(SH,r->x^r<>x)); m:=List(M,SizeBlist);
  pairs:=Set([1..n],x->[num[x],num[x^s]]);
  for p in pairs do i:=p[1]; j:=p[2];
   if i<>j and Length(orbs[j])>=2 and m[orbs[j][1]]<m[orbs[i][1]] then
    x:=orbs[i][1]; nb:=Filtered(Set(SK,q->x^q),w->num[w]=j);
    if ForAll(nb,w->IsSubsetBlist(M[x],M[w])) then return true; fi;
   fi; od;
  return false; end;

Analyse:=function(G,S,n)
 local memo,solv,closureS,stuck,orbsAdj,res;
 # S: set of perms closed under inverse, conj
 memo:=[];
 stuck:=function(H,SH,SK,s)
  local orbs,o,M,m,num,i,j,x,y,w,bad,pairs,p,nb,ok;
  orbs:=Orbits(H,[1..n]); num:=[]; for i in [1..Length(orbs)] do for x in orbs[i] do num[x]:=i; od; od;
  M:=List([1..n],x->List(SH,r->x^r<>x)); m:=List(M,SizeBlist);
  pairs:=Set([1..n],x->[num[x],num[x^s]]);
  for p in pairs do i:=p[1]; j:=p[2];
   if i<>j and Length(orbs[j])>=2 and m[orbs[j][1]]<m[orbs[i][1]] then
    x:=orbs[i][1]; nb:=Filtered(Set(SK,q->x^q),w->num[w]=j);
    if ForAll(nb,w->IsSubsetBlist(M[x],M[w])) then return true; fi;
   fi; od;
  return false; end;
 solv:=function(K)
  local e,SK,reps,r,Hs,todo,H,SH,s,L,found,q,ans,seen;
  for e in memo do if Size(e[1])=Size(K) and (e[1]=K or IsConjugate(G,e[1],K)) then return e[2]; fi; od;
  SK:=Filtered(S,s->s in K); ans:=true;
  reps:=[]; seen:=[]; for r in SK do if not r in seen then Add(reps,r); UniteSet(seen,AsSet(ConjugacyClass(K,r))); UniteSet(seen,Set(ConjugacyClass(K,r),z->z^-1)); fi; od;
  for r in reps do
   if Size(K)=Order(r) then continue; fi;
   found:=false; Hs:=[Subgroup(G,[r])]; todo:=[Hs[1]];
   while not found and todo<>[] do
    H:=Remove(todo,1); SH:=Filtered(SK,t->t in H);
    for s in SK do if not s in H then
      L:=ClosureGroup(H,s);
      if L=K then if not stuck(H,SH,SK,s) and solv(H) then found:=true; break; fi;
      elif Length(Hs)<LIM and not L in Hs then Add(Hs,L); Add(todo,L); fi;
    fi; od;
   od;
   if not found then ans:=false; if Length(Hs)>=LIM then ans:="lim"; fi; break; fi;
  od;
  Add(memo,[K,ans]); return ans; end;
 return solv(G); end;

isbase:=function(G,S,n)
 local b,L,B;
 for b in AllBlocks(G) do if 1 in b then L:=Stabilizer(G,Set(b),OnSets);
   if ForAny(S,t->t in L and ForAny(b,x->x^t<>x)) then return false; fi; fi; od;
 return true; end;
top:=function(G,S,n)
 local st,r,Hs,todo,H,SH,s,L,seenstuck;
 # minimal S-generated: r fixed up to conj+inverse (single class)
 r:=S[1]; Hs:=[Subgroup(G,[r])]; todo:=[Hs[1]];
 while todo<>[] do H:=Remove(todo,1); SH:=Filtered(S,t->t in H);
  for s in S do if not s in H then L:=ClosureGroup(H,s);
   if IsTransitive(L,[1..n]) then if not STUCK(H,SH,S,s,n) then return Concatenation("ok H=",String(Size(H))," orbits ",String(List(Orbits(H,[1..n]),Length))); fi;
   elif Length(Hs)<LIM and not L in Hs then Add(Hs,L); Add(todo,L); fi; fi; od; od;
 return "NO"; end;
run:=function(n,maxo,maxs)
 local t,G,c,r,S,res,ok,no,nb;
 ok:=0;no:=0;nb:=0;
 for t in [1..NrTransitiveGroups(n)] do G:=TransitiveGroup(n,t); if Size(G)<=maxo then
  for c in ConjugacyClasses(G) do r:=Representative(c);
   if r<>() and NrMovedPoints(r)<n and Size(c)<=maxs and Size(NormalClosure(G,Subgroup(G,[r])))=Size(G) then
    S:=Union(AsSet(c),Set(c,z->z^-1));
    if isbase(G,S,n) then res:=top(G,S,n); if res="NO" then no:=no+1; Print("NO n=",n," t=",t," |G|=",Size(G)," prim=",IsPrimitive(G,[1..n])," ord=",Order(r)," cls=",Size(c)," val=",Length(Difference(Set(S,q->1^q),[1])),"\n"); else ok:=ok+1; if n<=15 then Print("  t=",t," |G|=",Size(G)," ord=",Order(r)," cls=",Size(c)," ",res,"\n"); fi; fi; else nb:=nb+1; fi;
   fi; od; fi; od;
 Print("n=",n," base ok ",ok," base NO ",no," reducible ",nb,"\n"); end;
