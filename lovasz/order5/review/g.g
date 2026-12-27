
F:=FreeGroup("a","b","c");;a:=F.1;;b:=F.2;;c:=F.3;;
wd:=function(s) local r,x; r:=One(F); for x in s do r:=r*F.(Position("abc",x)); od; return r; end;;
base:=[a^2,b^2,c^2,(a*b)^3,(a*c)^5,(b*c)^5];;
tab:=function(ws,max) return CosetTableFromGensAndRels([a,b,c],Concatenation(base,List(ws,wd)),[]:max:=max,silent:=true); end;;
gens:=function(t) return List([1,3,5],i->PermList(t[i])); end;;
# qualifies: returns true or reason
qual:=function(g) local A,B,C,G,D,X,n;
 A:=g[1];B:=g[2];C:=g[3];G:=Group(g);n:=Size(G);
 if Order(A*C)<>5 then return "ac"; fi; if Order(B*C)<>5 then return "bc"; fi;
 if A=B then return "a=b"; fi;
 if Order(A*B)<>3 then return "ab"; fi;
 D:=Group(B,C); if Size(Intersection(D,D^A))<>1 then return "overlap"; fi;
 if n<110 then return "small"; fi;
 X:=GroupHomomorphismByImages(G,SymmetricGroup(2),g,[(1,2),(1,2),(1,2)]); if X=fail then return "nonbip"; fi;
 return true; end;;
