# all finite quotients G (order <= NN) of <a,b,c | a^2,b^2,c^2,(ab)^4>, as canonical coset tables, up to a<->b
# Usage: gap -q -c 'NN:=511;' list_groups.g < /dev/null   writes quo_511.txt (order, then the images of 1..n under a, b, c)
SetInfoLevel(InfoWarning,0);
if not IsBound(NN) then NN:=200; fi;
OUT:=Concatenation("quo_",String(NN),".txt"); PrintTo(OUT,""); ST:=OutputTextFile(OUT,false); SetPrintFormattingStatus(ST,false);
canon1:=function(t)  # t = list of 3 lists; renumber by BFS from point 1
 local n,num,ord,i,s,y,r;
 n:=Length(t[1]);num:=0*[1..n];ord:=[1];num[1]:=1;i:=1;
 while i<=Length(ord) do for s in [1..3] do y:=t[s][ord[i]]; if num[y]=0 then Add(ord,y);num[y]:=Length(ord);fi;od;i:=i+1;od;
 r:=List([1..3],s->List(ord,x->num[t[s][x]])); return r; end;
canon:=function(t) local x,y; x:=canon1(t);y:=canon1([t[2],t[1],t[3]]); if x<=y then return x; else return y; fi; end;
levels:=List([1..NN],i->[]); 
add:=function(t) local n; t:=canon(t);n:=Length(t[1]); if n<=NN then if not t in levels[n] then AddSet(levels[n],t); fi; fi; end;
# nonabelian part
Ls:=[];
for spec in [["A5",60,AlternatingGroup(5)],["L27",168,PSL(2,7)],["A6",360,AlternatingGroup(6)],["L28",504,PSL(2,8)],["L211",660,PSL(2,11)],["L213",1092,PSL(2,13)]] do
 if spec[2]<=NN then
  AA:=AutomorphismGroup(spec[3]); iso:=SmallerDegreePermutationRepresentation(Image(IsomorphismPermGroup(AA))); A:=Image(iso); T:=DerivedSubgroup(A); while not IsPerfectGroup(T) do T:=DerivedSubgroup(T);od;
  inv:=Concatenation([[One(A)]],List(Filtered(ConjugacyClasses(A),c->Order(Representative(c))=2),AsList)); 
  all:=Concatenation(inv);
  for a in List(inv,x->x[1]) do C:=Centralizer(A,a);
   for ob in Orbits(C,all) do b:=ob[1]; if (a*b)^4=One(A) then
    for oc in Orbits(Stabilizer(C,b),all) do c:=oc[1]; g:=Group(a,b,c,One(A)); if Size(g)<=NN and Size(g)>=Size(T) and IsSubset(g,T) then
      el:=AsSSortedList(g); id:=Position(el,One(g)); tt:=List([a,b,c],s->List(el,x->PositionSet(el,x*s)));
      # move identity to point 1
      if id=1 then p:=(); else p:=(1,id);fi; tt:=List(tt,l->List([1..Length(el)],i->l[i^p]^p));
      tt:=canon1(tt); AddSet(Ls,tt); 
    fi;od;fi;od;od;
 fi; od;
Print("nonabelian L: ",List(Ls,l->Length(l[1])),"\n");
inter:=function(s,t) # subdirect product
 local n,m,num,ord,i,k,x,y,r;
 n:=Length(s[1]);m:=Length(t[1]); ord:=[[1,1]]; num:=NewDictionary([1,1],true); AddDictionary(num,[1,1],1); r:=[[],[],[]]; i:=1;
 while i<=Length(ord) do x:=ord[i]; for k in [1..3] do y:=[s[k][x[1]],t[k][x[2]]]; if LookupDictionary(num,y)=fail then Add(ord,y); if Length(ord)>NN then return fail;fi; AddDictionary(num,y,Length(ord)); fi; r[k][i]:=LookupDictionary(num,y);od;i:=i+1;od; return r; end;
rels:=[[1,1],[2,2],[3,3],[1,2,1,2,1,2,1,2]];
ext:=function(t,p) 
 local n,F,M,g,r,row,x,s,Z,B,vs,Wdim,k,left,L,act,sub,dmax,build,E,sg,eq,v,mats,m,cf,irr,H,h,co,hb,basis,comp,cobs,VS,q,z,i,j,pos,lines;
 n:=Length(t[1]);F:=GF(p);z:=Zero(F);dmax:=LogInt(QuoInt(NN,n),p); if dmax<1 then return; fi;
 # cocycles: vectors of length 3n, index (s-1)*n+g
 M:=[]; for r in rels do for g in [1..n] do row:=ListWithIdenticalEntries(3*n,z);x:=g; for s in r do row[(s-1)*n+x]:=row[(s-1)*n+x]+One(F);x:=t[s][x];od;Add(M,row);od;od;
 M:=List(M,x->ImmutableVector(F,x)); M:=ImmutableMatrix(F,M);
 Z:=NullspaceMat(TransposedMat(M));
 B:=[]; for g in [1..n] do row:=ListWithIdenticalEntries(3*n,z); for s in [1..3] do row[(s-1)*n+g]:=row[(s-1)*n+g]-One(F); x:=t[s][g]; row[(s-1)*n+x]:=row[(s-1)*n+x]+One(F);od;Add(B,ImmutableVector(F,row));od;
 if RankMat(B)=0 then B:=[]; else B:=BaseMat(ImmutableMatrix(F,B)); fi;
 if Length(Z)=Length(B) then return; fi;
 # complement basis

 if B=[] then co:=List(Z,ShallowCopy); else co:=BaseSteinitzVectors(Z,B).factorspace; fi; # reps of W
 cobs:=ImmutableMatrix(F,Concatenation(co,B)); k:=Length(co);
 # left mult perms
 act:=[]; for s in [1..3] do L:=0*[1..n]; L[1]:=t[s][1]; q:=[1]; i:=1; while i<=Length(q) do for j in [1..3] do x:=t[j][q[i]]; if L[x]=0 then L[x]:=t[j][L[q[i]]]; Add(q,x);fi;od;i:=i+1;od;
  # bug guard: L[1] may be reached
  pos:=Concatenation(List([0..2],j->List([1..n],g->j*n+L[g])));
  h:=List(co,v->SolutionMat(cobs,ImmutableVector(F,v{pos})){[1..k]}); Add(act,ImmutableMatrix(F,h)); od;
 build:=function(S) # S = list of coefficient vectors, basis of submodule
  local d,vals,ph,N,enc,r,s,g,u,w,num;
  d:=Length(S);ph:=List(S*co,v->List(v,IntFFE));N:=n*p^d;r:=[];
  for s in [1..3] do row:=[]; for g in [1..n] do for u in [0..p^d-1] do w:=0;num:=u; for i in [1..d] do w:=w+((num mod p + ph[i][(s-1)*n+g]) mod p)*p^(i-1);num:=QuoInt(num,p);od; row[(g-1)*p^d+u+1]:=(t[s][g]-1)*p^d+w+1; od;od;Add(r,row);od;
  add(r); end;
 # d=1
 for sg in Tuples(Set([1,p-1]),3) do 
  eq:=TransposedMat(Concatenation(List([1..3],s->TransposedMat(act[s]-sg[s]*One(F)*act[1]^0))));
  VS:=NullspaceMat(eq); if Length(VS)>0 then for v in Subspaces(VectorSpace(F,VS),1) do build(BasisVectors(Basis(v)));od;fi;od;
 if dmax>=2 and k>=2 then
  m:=GModuleByMats(act,F); cf:=MTX.CollectedFactors(m);
  for irr in cf do irr:=irr[1]; if irr.dimension>=2 and irr.dimension<=dmax then
    H:=MTX.BasisModuleHomomorphisms(irr,m); 
    if Length(H)>0 then sub:=[]; for v in Subspaces(VectorSpace(F,IdentityMat(Length(H),F)),1) do h:=LinearCombination(H,BasisVectors(Basis(v))[1]); if RankMat(h)=irr.dimension then AddSet(sub,BaseMat(h)); fi; od; for h in sub do build(h);od;fi;
  fi;od;
 fi; end;
add([[1],[1],[1]]);
for n in [1..NN] do
 i:=1; 
 for t in ShallowCopy(levels[n]) do
  for l in Ls do u:=inter(t,l); if u<>fail and Length(u[1])>n then add(u); fi;
     if [t[2],t[1],t[3]]<>t then u:=inter(canon1([t[2],t[1],t[3]]),l); if u<>fail and Length(u[1])>n then add(u);fi;fi; od;
  for p in Primes do if n*p<=NN then ext(t,p);fi;od;
  AppendTo(ST,n," ",JoinStringsWithSeparator(List(Concatenation(t),String)," "),"\n");
 od;
 if Length(levels[n])>0 then Print(n,":",Length(levels[n])," ",Runtime(),"\n");fi;
 levels[n]:=[];
od;
Print("DONE\n");
