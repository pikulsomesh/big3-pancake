T:=function(n,t,o,r,val,sz,gens) local A,cc,reg;
 A:=Group(List(gens,PermList));
 reg:=ForAny(ConjugacyClassesSubgroups(A),c->Size(Representative(c))=n and IsTransitive(Representative(c),[1..n]));
 if not reg then Print("NONCAYLEY n=",n," tid=",t," |G|=",o," order r=",r," valency=",val," |Aut|=",sz," ",StructureDescription(A),"\n"); fi; end;
