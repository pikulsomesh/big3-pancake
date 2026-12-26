SetPrintFormattingStatus("*stdout*",false);
one:=function(p) local g,h,x,y,d,nn,a,act,im,H,A,e,ok;
 g:=PSL(2,p); ok:=false; while not ok do x:=Random(g);y:=Random(g); x:=x^(Order(x)/Gcd(2,Order(x))); y:=y^(Order(y)/Gcd(3,Order(y))); if Order(x)=2 and Order(y)=3 and Order(x*y)=4 then H:=Group(x,y); ok:=Size(H)=24; fi; od;
 d:=SylowSubgroup(H,2); nn:=Normalizer(g,d); if Size(nn)<>16 then Print("skip\n"); return; fi;
 a:=First(Elements(nn),z->not z in d); act:=FactorCosetAction(g,H); im:=Image(act); A:=Image(act,a); e:=Orbit(im,Set([1,1^A]),OnSets);
 Print("E PSL2(",p,")/S4 ",Index(g,H)," ",Length(e)); for x in e do Print(" ",x[1]," ",x[2]); od; Print("\n"); end;
