Read("lists.g");;
W:=function(s) return Product(List(s,x->rec(a:=a,b:=b,c:=c).([x]))); end;;
S:=List([1..5],k->(a*(b*c)^k*b)^3);; Append(S,[a*(b*c)^2*a*(b*c)^3*b*a*(b*c)^5, a*b*c*b*a*(b*c)^4*a*(b*c)^3]);;
for i in [1..7] do for j in [i+1..7] do R:=Concatenation(Pres(10,7),[S[i],S[j]]); T:=Tab(R,[b,c],100000); if T=fail then Print("PAIR open ",i," ",j," ",S[i]," ; ",S[j],"\n"); else U:=Tab(R,[],3000000); Print("PAIR ",i,j," ",Length(T[1])," ",Length(U[1])," ",Why(U,10,7),"\n"); fi; od; od;
Surv:=function(l,m,rel,file) local U,T,G,g,N,q,hom,o,D,D2,A,cnt,w,x,seen,i,ch,G2,ok,Q; 
 U:=Tab(Concatenation(Pres(l,m),[W(rel)]),[],3000000); T:=Tab(Concatenation(Pres(l,m),[W(rel)]),[b,c],3000000);
 g:=List([1,3,5],i->PermList(T[i])); G:=Group(g); Print(rel," order ",Length(U[1])," perm ",Size(G)," points ",Length(T[1]),"\n");
 for N in NormalSubgroups(G) do hom:=NaturalHomomorphismByNormalSubgroup(G,N); q:=List(g,x->Image(hom,x)); Q:=Image(hom,G);
   D:=Subgroup(Q,[q[2],q[3]]); ok:=Order(q[1]*q[3])=l and Order(q[2]*q[3])=m and Order(q[1]*q[2])=3 and Size(D)=2*m and Size(Intersection(D,D^q[1]))=1;
   # bipartite: all three generators odd under a sign character
   Print("  |N|=",Size(N)," quotient ",Size(Q)," lm&trivial overlap: ",ok," bipartite: ",Index(Q,Subgroup(Q,Concatenation([q[1]*q[2],q[2]*q[3]],[(q[1]*q[2])^q[1],(q[2]*q[3])^q[1]])))=2,"\n"); od;
 w:=ReplacedString(StringFile(file),"\r","");; w:=SplitString(w,"\n")[3]; x:=1; seen:=BlistList([1..Length(U[1])],[]); 
 for ch in w do seen[x]:=true; x:=U[2*Position("abc",ch)-1][x]; od; Print("  cycle: length ",Length(w)," distinct ",SizeBlist(seen)," closes ",x=1,"\n"); end;;
P:="../out/";; # run from the folder review
Surv(6,5,"acacbcbcbacbcb",Concatenation(P,"cycle_240.txt"));
Surv(8,7,"acacacbcbcbcbcbcbacb",Concatenation(P,"cycle_672a.txt"));
Surv(8,7,"acacacbcbcbcbcbacbcb",Concatenation(P,"cycle_672b.txt"));
Surv(7,6,"bacacacacabacacacaca",Concatenation(P,"cycle_2184.txt"));
Surv(7,8,"bacacacacabacacacaca",Concatenation(P,"cycle_21504.txt"));
QUIT;
