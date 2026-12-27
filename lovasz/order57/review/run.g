for j in jobs do t:=tab(j[3],MX); if t=fail then Print("FAIL ",j[2]," ",j[1],"\n"); else n:=Length(t[1]); q:=qual(gens(t),n);
 if q in ["ac","bc","a=b","ab","overlap","small"] then Print("EXC ",j[2]," ",j[1]," ",q," ",n,"\n"); else Print("FIN ",j[2]," ",j[1]," ",q," ",n,"\n"); fi; fi; od;
QUIT;
