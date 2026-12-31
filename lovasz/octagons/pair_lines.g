# random finite groups with |ab| = 4, z = (ab)^2, zcz = b(bc)^K, |bc| = M, and aba not in <b,c>
# Usage: gap -q -o 2g -c "SizeScreen([4000]);;M:=4;K:=3;SEED:=2;TT:=25;PAR:=1;LIM:=6000;" pair_lines.g < /dev/null | grep "^@" > groups.txt
# PAR = parity of |G|/4M, LIM = largest order, TT = seconds
SetInfoLevel(InfoWarning,0);
Reset(GlobalMersenneTwister,SEED);;
F:=FreeGroup("b","c","z");b:=F.1;c:=F.2;z:=F.3;
grE:=F/[b^2,c^2,z^2,(b*z)^2,(b*c)^M,z*c*z*(b*(b*c)^K)^-1];
iso:=IsomorphismPermGroup(grE);P:=Image(iso);gE:=List(GeneratorsOfGroup(grE),x->Image(iso,x));

cl:=List(ConjugacyClassesSubgroups(P),Representative);cl:=Filtered(cl,h->Index(P,h)<=16);
acts:=List(cl,h->List(gE,g->Permutation(g,RightCosets(P,h),OnRight)));sz:=List(cl,h->Index(P,h));
seen:=[];t0:=Runtime();odd:=0;tot:=0;
shift:=function(p,s,n) return MappingPermListList([s+1..s+n],List([1..n],i->i^p+s)); end;
while Runtime()-t0<TT*1000 do
 n:=0;B:=();C:=();pz:=();lim:=Random([6..20]);
 while n<lim do i:=Random([1..Length(sz)]);if n+sz[i]<=24 then B:=B*shift(acts[i][1],n,sz[i]);C:=C*shift(acts[i][2],n,sz[i]);pz:=pz*shift(acts[i][3],n,sz[i]);n:=n+sz[i];else lim:=n;fi;od;
 # V4 orbits by type
 V:=Group(B,pz,());O:=List(Orbits(V,[1..n]),x->x);
 ty:=function(o) local x;x:=o[1];if Length(o)=4 then return 1;elif Length(o)=1 then return 5;elif x^B=x then return 2;elif x^(B*pz)=x then return 3;else return 4;fi;end;
 T:=List([1..5],i->Filtered(O,o->ty(o)=i));
 if Length(T[2])=Length(T[3]) then
  A:=[1..n];
  # set x^a=y and extend: a b = bz a ; a z= z a
  put:=function(x,y) local w; for w in [[(),()],[B,B*pz],[pz,pz],[B*pz,B]] do A[x^w[1]]:=y^w[2];A[y^w[2]]:=x^w[1];od;end;
  ok:=true;
  p:=Shuffle(ShallowCopy(T[3]));for i in [1..Length(p)] do put(T[2][i][1],Random(p[i]));od;
  for i in [1,4,5] do p:=Shuffle(ShallowCopy(T[i]));while Length(p)>0 do o:=Remove(p); if Length(p)>0 and Random([1..3])>1 then q:=Remove(p);put(o[1],Random(q)); else x:=o[1]; if i=5 then ; elif i=4 then A[x]:=x;A[x^B]:=x^(B*pz);if x^(B*pz)<>x^B then A[x^B]:=x^(B*pz);fi; if Random([1,2])=1 then A[x]:=x^pz;A[x^pz]:=x;fi; A[x^B]:=A[x]^(B*pz); else y:=Random([x,x^pz]);A[x]:=y;A[y]:=x;A[x^B]:=y^(B*pz);A[y^(B*pz)]:=x^B;fi;fi;od;od;
  A:=PermList(A);
  if A<>fail and A^2=() and (A*B)^2=pz and Order(B*C)=M and Order(A*B)=4 and pz*C*pz=B*(B*C)^K then
   G:=Group(A,B,C);D:=Group(B,C);
   if not A*B*A in D and IsTransitive(G,MovedPoints(G)) then tot:=tot+1;s:=Size(G);nn:=s/(4*M);key:=[s,Order(A*C),Order(A*B*C)]; 
    if s<=LIM and nn mod 2=PAR then odd:=odd+1; if not key in seen then AddSet(seen,key); Print("@",M," ",K," ",List([A,B,C],p->ListPerm(p,n)),"\n");fi;fi;
   fi;fi;fi;
od;
Print("M ",M," K ",K," total ",tot," odd ",odd,"\n");
