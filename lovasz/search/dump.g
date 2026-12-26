LoadPackage("transgrp");
dump:=function(n,lo,hi) local i,g,x; for i in [lo..hi] do g:=TransitiveGroup(n,i); x:=SmallGeneratingSet(g); Print(n," ",i," ",Length(x)); for g in x do Print(" ",JoinStringsWithSeparator(List([1..n],j->j^g)," ")); od; Print("\n"); od; end;
SizeScreen([100000,1000]);
