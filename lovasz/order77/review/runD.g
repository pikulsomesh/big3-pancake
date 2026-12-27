tabH:=function(ws,H,max) return CosetTableFromGensAndRels([a,b,c],Concatenation(base,List(ws,wd)),H:max:=max,silent:=true); end;;
for j in jobs do done:=false; for H in [["bc",[b,c]],["ac",[a,c]],["ab",[a,b]]] do if not done then t:=tabH(j[3],H[2],MX); if t<>fail then done:=true; g:=gens(t); ix:=Length(t[1]);
 if ix=1 then Print("INDEX1 ",j[2]," ",j[1]," ",H[1],"\n"); else K:=Group(g); Print("INDEX ",j[2]," ",j[1]," ",H[1]," ",ix," size ",Size(K)," orders ",Order(g[1]*g[3])," ",Order(g[2]*g[3])," ",Order(g[1]*g[2])," a=b ",g[1]=g[2]," ov ",Size(Intersection(Group(g[2],g[3]),Group(g[1],g[1]*g[3]*g[1],g[1]*g[2]*g[1]))),"\n"); fi; fi; fi; GASMAN("collect"); od;
 if not done then Print("FAIL ",j[2]," ",j[1],"\n"); fi; od;
QUIT;
