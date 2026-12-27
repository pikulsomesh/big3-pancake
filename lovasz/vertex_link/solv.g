# M, LIM set before. Quotients of [3,M] by iterated abelian chief factors. Output regular reps "M n a b r"
SizeScreen([100000,1000]);;
canon:=function(P) local n,lab,ord,i,s,j; n:=Length(P[1]); ord:=[1]; lab:=ListWithIdenticalEntries(n,0); lab[1]:=1; i:=1;
 while i<=Length(ord) do for s in P do j:=s[ord[i]]; if lab[j]=0 then Add(ord,j); lab[j]:=Length(ord); fi; od; i:=i+1; od;
 return List(P,s->List(ord,x->lab[s[x]])); end;;
rels:=[[1,1],[2,2],[3,3],[1,2,1,2,1,2],[1,3,1,3],Concatenation(List([1..M],i->[2,3]))];;
covers:=function(P,p,maxdim) local n,F,eq,rows,x,r,row,y,s,Z,cb,z,f,comp,B,k,mats,tr,g,Lg,seen,i,j,mod_,subs,U,out,cocyc,vec,new,d,pows,idx,u,V,q,W,t;
 n:=Length(P[1]); F:=GF(p); rows:=[];
 for x in [1..n] do for r in rels do row:=ListWithIdenticalEntries(3*n,Zero(F)); y:=x; for s in r do row[3*(y-1)+s]:=row[3*(y-1)+s]+One(F); y:=P[s][y]; od; if y<>x then Error("rel"); fi; Add(rows,row); od; od;
 # gauge: tree edges zero -> kills coboundaries
 seen:=ListWithIdenticalEntries(n,false); seen[1]:=true; W:=[1]; for x in W do for s in [1..3] do y:=P[s][x]; if not seen[y] then seen[y]:=true; Add(W,y); row:=ListWithIdenticalEntries(3*n,Zero(F)); row[3*(x-1)+s]:=One(F); Add(rows,row); fi; od; od;
 rows:=ImmutableMatrix(F,Set(rows)); Z:=NullspaceMat(TransposedMat(rows)); k:=Length(Z); if k=0 then return []; fi;
 # left translation by generator g: perm commuting with P, sending 1 to P[g][1]
 mats:=[]; V:=Basis(VectorSpace(F,Z),Z);
 for g in [1..3] do Lg:=ListWithIdenticalEntries(n,0); Lg[1]:=P[g][1]; W:=[1]; for x in W do for s in [1..3] do y:=P[s][x]; if Lg[y]=0 then Lg[y]:=P[s][Lg[x]]; Add(W,y); fi; od; od;
  B:=[]; for z in Z do vec:=ListWithIdenticalEntries(3*n,Zero(F)); for x in [1..n] do for s in [1..3] do vec[3*(x-1)+s]:=z[3*(Lg[x]-1)+s]; od; od;
   # re-gauge
   f:=ListWithIdenticalEntries(n,Zero(F)); seen:=ListWithIdenticalEntries(n,false); seen[1]:=true; W:=[1]; for x in W do for s in [1..3] do y:=P[s][x]; if not seen[y] then seen[y]:=true; f[y]:=f[x]-vec[3*(x-1)+s]; Add(W,y); fi; od; od;
   for x in [1..n] do for s in [1..3] do vec[3*(x-1)+s]:=vec[3*(x-1)+s]+f[x]*(-1)^1*(-1)-0*Z[1][1]; od; od;
   for x in [1..n] do for s in [1..3] do vec[3*(x-1)+s]:=vec[3*(x-1)+s]-f[P[s][x]]; od; od;
   # want vec+ f(x)... sign fix: try both
   y:=Coefficients(V,vec); if y=fail then for x in [1..n] do for s in [1..3] do vec[3*(x-1)+s]:=vec[3*(x-1)+s]-2*f[x]+2*f[P[s][x]]; od; od; y:=Coefficients(V,vec); fi; if y=fail then Error("gauge"); fi;
   Add(B,y); od; Add(mats,ImmutableMatrix(F,B)); od;
 subs:=MTX.BasesMinimalSubmodules(GModuleByMats(mats,F));
 out:=[]; for U in subs do d:=Length(U); if n*p^d<=LIM then cocyc:=List(U*Z,v->List(v,IntFFE)); 
   new:=[[],[],[]]; for x in [1..n] do for i in [0..p^d-1] do t:=i; u:=[]; for j in [1..d] do Add(u,t mod p); t:=QuoInt(t,p); od;
     for s in [1..3] do idx:=0; for j in [d,d-1..1] do idx:=idx*p+((u[j]+cocyc[j][3*(x-1)+s]) mod p); od; new[s][(x-1)*p^d+i+1]:=(P[s][x]-1)*p^d+idx+1; od; od; od;
   Add(out,canon(new)); fi; od; return out; end;;
STR:=OutputTextFile(OUT,false);; SetPrintFormattingStatus(STR,false);;
seenall:=[];; queue:=[[[1],[1],[1]]];; # start trivial
if IsBound(START) then queue:=List(START,canon); fi;
while Length(queue)>0 do P:=Remove(queue,1); n:=Length(P[1]); for p in [2,3,5,7,11,13] do if n*p<=LIM then for q in covers(P,p,0) do if not q in seenall then AddSet(seenall,q); Add(queue,q);
   m:=Order(PermList(q[2])*PermList(q[3])); if m=M and Length(q[1])<=LIM then AppendTo(STR,M," ",Length(q[1])," ",JoinStringsWithSeparator(List(Concatenation(q),t->String(t-1))," "),"\n"); fi; fi; od; fi; od; SortBy(queue,q->Length(q[1])); od;
Print(M," ",Length(seenall),"\n"); QUIT;
