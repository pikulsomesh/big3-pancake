from rule import canon_br, coset_key, count_cycles, bracelets
import sys, collections
def extractS(n,path):
    s=open(path).read().strip(); fl=[n,n-1,n-2]
    p=tuple(range(1,n+1)); used={}
    prevg=int(s[-1])
    for ch in s:
        g=int(ch)
        m=({0,1,2}-{g,prevg}).pop()
        used[p]=m
        p=p[:fl[g]][::-1]+p[fl[g]:]; prevg=g
    S=set(); bad=0
    st=collections.defaultdict(set)
    for q,m in used.items(): st[coset_key(q)].add(m)
    for k,v in st.items():
        if len(v)!=1: bad+=1
        if v=={1}: S.add(k)
    return S,bad,len(st)
if __name__=='__main__':
    # usage: python3 extract.py NMAX [prefix]   e.g. prefix gham (bracelet-gluing cycles)
    prefix=sys.argv[2] if len(sys.argv)>2 else 'gham'
    for n in range(5,int(sys.argv[1])+1):
        S,bad,tot=extractS(n,f'{prefix}_{n}.txt')
        print('n',n,'|S|',len(S),'of',tot,'inconsistent',bad,'check',count_cycles(n,S) if n<=8 else '-')
        byx=collections.Counter(x for x,C in S); print('  by x',sorted(byx.items()))
        if n<=6:
            for x,C in sorted(S): print('   ',x,C)
