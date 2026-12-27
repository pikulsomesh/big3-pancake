# E1 with t^2 of order 7: subdirect product of the reflection group mod p (rep (-1,1)) with the dihedral group of order 14
import sys
def run(p):
    for th in [x for x in range(p) if (x**3+x*x-2*x-1)%p==0]:
        g=[[-1,-1,th],[-1,-1,th],[th,th,-1]]
        M=[tuple(tuple(g[i][c]%p if r==i else int(r==c) for c in range(3)) for r in range(3)) for i in range(3)]
        mm=lambda A,B:tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3))%p for j in range(3)) for i in range(3))
        # dihedral: (e,k): x->(-1)^e x + k mod 7
        dm=lambda f,h:((f[0]^h[0]),(f[1]+(-1)**f[0]*h[1])%7)
        mul=lambda x,y:(mm(x[0],y[0]),dm(x[1],y[1]))
        G={'a':(M[0],(1,0)),'b':(M[1],(1,0)),'c':(M[2],(1,1))}
        E=(tuple(tuple(int(i==j) for j in range(3)) for i in range(3)),(0,0))
        def ev(w):
            r=E
            for x in w:r=mul(r,G[x])
            return r
        def o(g):
            k=1;x=g
            while x!=E:x=mul(x,g);k+=1
            return k
        D={ev('bc'*i+s) for i in range(7) for s in('','b')};D2={ev('ac'*i+s) for i in range(7) for s in('','a')}
        cj=lambda S,g:{mul(mul(G[g],d),G[g]) for d in S}
        seen={E};st=[E]
        if p<=29:
            while st:
                x=st.pop()
                for y in G.values():
                    z=mul(x,y)
                    if z not in seen:seen.add(z);st.append(z)
        print('p',p,'orders ab ac bc',o(ev('ab')),o(ev('ac')),o(ev('bc')),'k',o(ev('abac')),'E1',ev('abcbabcbabacabac')==E,'overlap',len(D&cj(D,'a')),len(D2&cj(D2,'b')),'|G|',len(seen) if p<=29 else '-',flush=True)
for p in(7,13,29,41,43):run(p)
