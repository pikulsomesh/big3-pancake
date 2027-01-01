# certificates for excluded pairs of words and for relation+word
import re,pickle,time
from plan import *
opens=[int(x) for x in re.findall(r'\((\d+), \[',s[s.index('opens :='):s.index('no :=',s.index('opens :='))])]
RL=[dig(n) for n in opens]; assert set(RL)==set(R1) and len(RL)==72
nh=[j for j in range(16,52)]
CP={tuple(x) for x in json.load(open('compat.json'))}
def best(R,lims=(500,2000,8000,40000,200000)):
    for L in lims:
        try: return gen(7,7,R,None,'d',L)
        except AssertionError: pass
if __name__=='__main__':
    t=time.time()
    P=[(i,j) for i in nh for j in nh if i<j and WW.get((WD[i],WD[j]),'open').startswith('excl')]
    Q=[(i,j) for i in range(72) for j in nh if (j,RL[i]) not in CP]
    print(len(P),len(Q))
    with ThreadPoolExecutor(4) as e:
        a=list(e.map(lambda p: best(rel(WD[p[0]])+rel(WD[p[1]])),P)); print(time.time()-t,flush=True)
        b=list(e.map(lambda p: best(rel(WD[p[1]])+[RL[p[0]]]),Q))
    print([p for p,x in zip(P,a) if not x],[p for p,x in zip(Q,b) if not x]); print(sum(len(cd(x)) for x in a if x),sum(len(cd(x)) for x in b if x),time.time()-t)
    pickle.dump((P,a,Q,b),open('ta.pkl','wb'))
