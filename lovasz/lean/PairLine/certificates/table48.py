"""Usage: python3 table48.py DIR, with the output of table.cpp for the two groups in DIR/A.txt and DIR/B.txt.
Finds a Hamilton cycle in each group and prints Tables.lean."""
import sys
sys.setrecursionlimit(10000)
def cyc(t,N):
    path=[0];w=[];seen={0}
    def rec(x):
        if len(path)==N:
            for g in range(3):
                if t[3*x+g]==0: w.append(g);return True
            return False
        opts=[]
        for g in range(3):
            y=t[3*x+g]
            if y not in seen: opts.append((sum(t[3*y+h] not in seen for h in range(3)),g,y))
        for _,g,y in sorted(opts):
            seen.add(y);path.append(y);w.append(g)
            if rec(y):return True
            seen.discard(y);path.pop();w.pop()
        return False
    assert rec(0);return w
print('''import OrderSix.Table

/-! The tables of the two groups with 48 elements that `Small.lean` needs, and a Hamilton cycle in each.
Written by `certificates/make48.sh`. -/

set_option maxRecDepth 100000

namespace PairLine

open OrderSix
''')
for n in 'AB':
    L=open(sys.argv[1]+'/'+n+'.txt').read().split('\n');N,q=int(L[0]),int(L[1]);r,b,nd,ns=L[2].split();T,S,rho,tab=L[3:7]
    t=list(map(int,L[7].split()));H=cyc(t,N);assert N==48==len(H)
    x=0;s=set()
    for g in H:s.add(x);x=t[3*x+g]
    assert x==0 and len(s)==48
    print(f'''def cert{n} : Cert := ⟨{r}, {b}, {nd}, {ns}, {T}, {S}, 0⟩

def tab{n} : Tab := ⟨{N}, {q}, {rho}, {tab}⟩

/-- `{''.join('abc'[g] for g in H)}` -/
def ham{n} : List ℕ := {H}
''')
print('end PairLine')
