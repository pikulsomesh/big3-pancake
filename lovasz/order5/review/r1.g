Read("g.g");Read("single.g");
res:=[];;
for j in jobs do t:=tab(j[2],1500000); if t=fail then Print(j[1]," OPEN\n"); else g:=gens(t); q:=qual(g); if q in ["ac","bc","a=b","ab","overlap","small"] then Print(j[1]," excluded ",q," ",Length(t[1]),"\n"); else Print(j[1]," FINITE ",Length(t[1])," ",q,"\n"); fi; fi; od;
QUIT;
