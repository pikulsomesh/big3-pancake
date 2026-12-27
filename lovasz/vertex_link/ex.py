import sys
# for each input group: orders |bc|,|ac|, |D∩aDa|, |E∩bEb|, d' and |set of E-points visited by <b,c>|
seen=set()
for line in open(sys.argv[1]):
    t=list(map(int,line.split())); m,n=t[:2]; a,b,r=[tuple(t[2+i*n:2+(i+1)*n]) for i in range(3)]
    mul=lambda p,q: tuple(q[x] for x in p)
    c=r
    for x in (b,r,b,r): c=mul(c,x)
    e=tuple(range(n))
    def dih(x,y):
        S={e};st=[e]
        while st:
            g=st.pop()
            for z in (x,y):
                h=mul(g,z)
                if h not in S: S.add(h);st.append(h)
        return S
    D=dih(b,c);E=dih(a,c)
    dD=D&{mul(mul(a,x),a) for x in D}; dE=E&{mul(mul(b,x),b) for x in E}
    inv=lambda p: tuple(sorted(range(n),key=lambda i:p[i]))
    key=(m,len(D),len(E),len(dD),len(dE),len(D&E),len(dih(mul(a,b),mul(b,c))) if 0 else 0)
    if key in seen: continue
    seen.add(key)
    print("m",m,"|D|",len(D),"|E|",len(E),"|D^aDa|",len(dD),"|E^bEb|",len(dE),"|D^E|",len(D&E))
