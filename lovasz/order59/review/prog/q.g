SetInfoLevel(InfoWarning,0);;
HEX_SHA:=function(c) local h,l,x; h:=7; for l in c do for x in l do h:=(h*1000003+x) mod 2305843009213693951; od; od; return h; end;;
canon:=function(P,o1) local ix,Q,i,j,y; ix:=[];Q:=[o1];ix[o1]:=1;i:=1; while i<=Length(Q) do for j in [1..3] do y:=Q[i]^P[j]; if not IsBound(ix[y]) then Add(Q,y);ix[y]:=Length(Q);fi;od;i:=i+1;od; return List([1..3],j->List(Q,x->ix[x^P[j]]));end;;
for id in LL do Read(Concatenation("tabs/",String(id),".g")); g:=[g0,g1,g2];G:=Group(g); n:=Maximum(1,LargestMovedPoint(G));
 for N in NormalSubgroups(G) do
  O:=Orbits(N,[1..n]); ix:=[]; for i in [1..Length(O)] do for x in O[i] do ix[x]:=i;od;od;
  q:=List(g,p->PermList(List(O,o->ix[o[1]^p]))); H:=Group(q);A:=q[1];B:=q[2];C:=q[3];
  if Order(A*C)=5 and Order(B*C)=9 and Order(A*B)=3 and not A in Group(B,C) and Size(Intersection(Group(A,C),Group(A,C)^B))=1 then
   bip:=GroupHomomorphismByImages(H,SymmetricGroup(2),q,[(1,2),(1,2),(1,2)])<>fail;
   ov:=Size(Intersection(Group(B,C),Group(B,C)^A));
   if Size(H)*Size(N)<>Size(G) then Print("NOTE nonfaithful quotient ",id," ",Size(G)," ",Size(N)," ",Size(H),"\n"); fi;
   c:=canon(q,ix[1]); Print("MG id",id," order ",Size(H)," points10 ",Length(O)," bip ",bip," ov9 ",ov," key ",HEX_SHA(c),"\n");
  fi; od; Print("done ",id," size ",Size(G)," normals ",Length(NormalSubgroups(G)),"\n"); od; QUIT;
