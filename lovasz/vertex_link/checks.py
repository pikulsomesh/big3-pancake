from math import sqrt
from local import run
import local
# 1 local configuration Lemma 1 (x-type) j=3, and twin type, all m<=130
bad=0
for m in range(8,131,2):
    if m%3==0: continue
    j=3; i=0 if m%3==2 else m-1
    t1=[(('z',0),j),('A',0),('X',0)]; t2=[(('z',0),j+1),('X',m-1),('B',0)]
    if run(m,[t1,t2],[i])!=1: bad+=1; print("bad",m)
    for k in range(2,m-1):   # twin u at position m/2; triangle (u,z_a,z_{a+k}) ccw: z_a corner m/2-1, z_{a+k} corner m/2
        q=0 if m%3==1 else 1
        a=(q-k)%m
        if run(m,[[('u',0),(('z',a),m//2-1),(('z',q),m//2)]],[0])!=1: bad+=1; print("bad twin",m,k)
print("local bad:",bad)
# 2 scaled inequality for m>=500
st=.002; mn=9
e=0.0
while e<=.2+1e-9:
    g=.786
    while g<=1.5741:
        p=e-.2+.002; X=(p+sqrt(p*p+4*(.2*g+.002)))/2
        mn=min(mn,2*g*(1-X)-1+e); g+=st
    e+=st
print("min of 2g(1-X)-(1-e):",mn)
# 3 graph of Lemma K inequality etc: ring count m=8,10
for m in (8,10):
    for al in range(1,m-3):
        for h in range(al+2,60):
            if 2*h*m+3*(m+2)>m*(m+4+al): break
            if m+(h-1)*(2*m-4)<=m+4+2*al+h*(al+3): print("K fails",m,al,h)
# 4 analytic Theorem A
for m in range(14,3001,2):
    J=(m-5)//3
    for al in range(0,m-3):
        g=(al+2)*(m-al-3)-m-(al+3)*J+2
        if g<=0 and not (al+1)*4*(m-3)+m>m*(m+al)-10: print("A fails",m,al)
print("end")
