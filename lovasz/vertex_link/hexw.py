# Fermat-type graphs K(n,n,n): search a Hamilton cycle made of whole hexagons: directed Hamilton cycle on N=<x,y normal closure> of index 12, u->ux,u->uy (HEXAGON_WORDS Prop.)
# choices constant on cosets of <x y^-1>
import sys,random
random.seed(3)
for line in open(sys.argv[1]):
    t=list(map(int,line.split())); m,n=t[:2]
    if n!=3*m*m: continue
    a,b,r=[t[2+i*n:2+(i+1)*n] for i in range(3)]
    ap=lambda g,w:(ap({'a':a,'b':b,'r':r}[w[0]][g],w[1:]) if w else g)
    c='rbrbr'
    X=[ap(g,('a'+c)*2) for g in range(n)]; Y=[ap(g,('b'+c)*2) for g in range(n)]
    O={0};st=[0]
    while st:
        g=st.pop()
        for h in (X[g],Y[g]):
            if h not in O: O.add(h);st.append(h)
    com=all(Y[X[g]]==X[Y[g]] for g in range(n))
    iX={X[g]:g for g in range(n)}
    # arrows: ux = u'y  -> same choice class
    iY={Y[g]:g for g in range(n)}
    cl={};k=0
    for u in O:
        if u in cl: continue
        q=u
        while q not in cl: cl[q]=k; q=iY[X[q]]
        k+=1
    found=False
    import itertools
    it=itertools.product((0,1),repeat=k) if k<=16 else ([random.randint(0,1) for _ in range(k)] for _ in range(60000))
    for ch in it:
        u=0;L=0
        while True:
            u=X[u] if ch[cl[u]] else Y[u]; L+=1
            if u==0: break
        if L==len(O): found=True;break
    print("m",m,"|G|",n,"|<x,y>|",len(O),"commute",com,"normal index 12:",n==12*len(O),"classes",k,"directed Hamilton cycle:",found)
