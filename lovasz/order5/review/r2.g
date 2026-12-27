Read("g.g");Read("pairs.g");Read("cyc.g");Read("jj.g");
bad:=["ac","bc","a=b","ab","overlap","small"];;
H:=[];; # finite groups
do1:=function(L,nm) local j,t,g,q,cnt; cnt:=[0,0,0];
 for j in L do t:=tab(j[2],2000000); if t=fail then cnt[3]:=cnt[3]+1; Print(nm," OPEN ",j[1],"\n"); else g:=gens(t); q:=qual(g);
  if q in bad then cnt[1]:=cnt[1]+1; else cnt[2]:=cnt[2]+1; Add(H,[j[1],g]); Print(nm," FINITE ",Length(t[1])," ",q," ",j[1],"\n"); fi; fi; od;
 Print(nm," excluded/finite/open ",cnt,"\n"); end;;
H:=[];;for j in jj do Add(H,[j[1],gens(tab(j[2],2000000))]); od;
HH:=H;;
# W1, W2
inv:=function(s) return Reversed(s); end;;
com:=function(x,y) return Concatenation(x,y,inv(x),inv(y)); end;;
x:="bcacbcacb";;t:="abac";;g:="bcbca";;h:="bacbca";;gh:=Concatenation(g,h);;
R:=p->[Concatenation("c",p,"c",p),Concatenation("aba",p,"aba",p)];;
ev:=function(s,G) local r,y; r:=(); for y in s do r:=r*G[Position("abc",y)]; od; return r; end;;
for q in [["W1","abcbcacbca",[com(com(x,g),t),com(Concatenation(gh,t,inv(gh)),t)]],["W2","bcbacacabcbc",[com(com("acbcb",x),t)]]] do
 T:=tab(Concatenation(R(q[2]),q[3]),4000000);
 if T=fail then Print(q[1]," fail\n"); else G:=gens(T); K:=Group(G); Print(q[1]," order ",Size(K)," |t| ",Order(ev(t,G)),"\n");
  for n in [0..Order(ev(t,G))-1] do z:=ev(q[2],G)*ev(t,G)^-n; N:=NormalClosure(K,Subgroup(K,[z])); f:=NaturalHomomorphismByNormalSubgroup(K,N); Print(" ",n,":",qual(List(G,y->Image(f,y)))); od; Print("\n"); fi; od;
# quotients
canon:=function(G) local K,num,q,i,y,z,r,reg,f; K:=Group(G); f:=IsomorphismPermGroup(K); reg:=List(G,y->Image(f,y)); K:=Group(reg);
 f:=RegularActionHomomorphism(K); reg:=List(reg,y->Image(f,y));
 q:=[1];num:=[];num[1]:=1;r:=[];i:=1; while i<=Length(q) do for y in reg do z:=q[i]^y; if not IsBound(num[z]) then Add(q,z); num[z]:=Length(q); fi; Add(r,num[z]); od; i:=i+1; od; return r; end;;
C:=[];;
for hx in HH do K:=Group(hx[2]); for N in NormalSubgroups(K) do if Size(K)/Size(N)>=110 then f:=NaturalHomomorphismByNormalSubgroup(K,N); G:=List(hx[2],y->Image(f,y)); if qual(G)=true then AddSet(C,canon(G)); fi; fi; od; od;
Print("finite groups ",Length(HH)," qualifying marked groups ",Length(C)," orders ",Collected(List(C,r->Length(r)/3)),"\n");
S:=[];;ok:=0;;
for q in cyc do T:=tab(q[2],2000000); G:=gens(T); AddSet(S,canon(G)); p:=1; seen:=BlistList([1..Length(T[1])],[]); for y in q[4] do p:=p^G[Position("abc",y)]; seen[p]:=true; od; if p=1 and SizeBlist(seen)=Length(T[1]) and Length(q[4])=Length(T[1]) and q[3]=Length(T[1]) then ok:=ok+1; fi; od;
Print("cycles ok ",ok," same set of groups ",S=C,"\n");
QUIT;
