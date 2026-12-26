"""One-directional sweeps on a line: is the largest number of carries in k left sweeps equal to
sum over pancakes of min(L, k-R)?  L, R = left and right moves the pancake needs (inversions)."""
import sys, itertools
def subs(n):
    out=[]
    for m in range(1<<(n-1)):
        I=[i for i in range(n-1) if m>>i&1]; r=sum(1 for i in I if i+1 not in I); p=list(range(n))
        for i in reversed(I): p[i],p[i+1]=p[i+1],p[i]
        out.append((tuple(p),len(I),r))
    return out
def main(n,K,red):
    ln=lambda p: sum(p[j]>p[i] for i in range(n) for j in range(i))
    LN={p:ln(p) for p in itertools.permutations(range(n))}; S={tuple(range(n)):0}; G=subs(n)
    for k in range(1,K+1):
        T={}
        for p,v in S.items():
            for g,l,r in G:
                q=tuple(p[i] for i in g)
                if red and LN[q]!=LN[p]+l: continue
                if T.get(q,-1)<v+r: T[q]=v+r
        S=T; bad=reach=0
        for p in LN:
            R=[sum(p[j]>p[i] for j in range(i)) for i in range(n)]; L=[sum(p[j]<p[i] for j in range(i+1,n)) for i in range(n)]
            ok=max(R)<=k; reach+=ok!=(p in S)
            if p in S and ok: bad+=S[p]!=sum(min(a,k-b) for a,b in zip(L,R))
        print(f"n={n} k={k} {'minimum swaps' if red else 'any swaps'}: targets {len(S)}, reachability mismatches {reach}, formula mismatches {bad}",flush=True)
if __name__=="__main__": main(int(sys.argv[1]),int(sys.argv[2]),bool(int(sys.argv[3])))
