# recursion over the sets of words that hold
import sys,pickle,copy,threading
from plan import *
R0,MC0=pickle.load(open('plan2_2.pkl','rb'))
def ONE(L,lim): return {l.split('\t')[0]:l.split('\t')[-1] for l in subprocess.run(['/tmp/o7/rel','7','7','ONE',str(lim)],input=''.join(f"{n}|{';'.join(R)}\n" for n,R in L),capture_output=True,text=True,cwd='/tmp/o7').stdout.split('\n') if '\t' in l}
nh=nohex; MM={}
def clean(w,R):
    k=(w,tuple(R))
    if k not in MM:
        L=[(str(e),R+rel(w+dw(e)+'a'*(len(w+dw(e))%2))) for e in range(14)]
        for lim in(3000,300000):
            o=ONE(L,lim); L=[x for x in L if not o[x[0]].startswith('excl')]
            if not L or any(o[x[0]].startswith('fin') for x in L): break
        MM[k]=not L
    return MM[k]
ok2=lambda i,j: op(WW.get((WD[i],WD[j]),'open')) or WW.get((WD[i],WD[j]),'').startswith('fin')
CPs={tuple(x) for x in json.load(open('compat.json'))}
def others(S,r):
    c=[j for j in nh if j not in S and (j,r) in CPs and all(ok2(i,j) for i in S)]
    o=ONE([(str(j),rels([WD[i] for i in S+[j]])+[r]) for j in c],300000)
    return [j for j in c if not o[str(j)].startswith('excl')]
EC={}
def cand(S,r,lev):
    k=(tuple(S),r,lev)
    if k not in EC:
        L,dep=((100000,2),(300000,3),(2000000,3))[lev]; Q=[WD[i] for i in S]
        E=[('p',e) for e in edges([('k',rels(Q)+[r],';'.join(Q))],L,dep)['k']]+([('r',e) for e in edges([('k',[r],'')],L,dep)['k']] if lev<2 else [])
        EC[k]=sorted(E,key=lambda c:(len(mids(c[1])),c[0]=='p'))
    return EC[k]
def attempt(S,H,r,lev):
    G=base(set(H)); u=[]; K=rels([WD[i] for i in S])+[r]
    for k,(a,ds,b,z) in cand(S,r,lev):
        if G.done(): break
        G2=copy.deepcopy(G); new=G2.add(a,b,z[0]) if z[1]==0 else G2.join(a,b)
        if not new or not all(clean(w,K) for w in mids((a,ds,b,z))): continue
        G=G2; u.append((k,(a,ds,b,z)))
    return u if G.done() else None
def solve(S,r):   # list of (S,H,links) and failures
    o=others(S,r)
    for lev in(0,1):
        u=attempt(S,S+o,r,lev)
        if u is not None: return [(S,S+o,r,u)]
    for lev in(0,1,2):
        u=attempt(S,S,r,lev)
        if u is not None: break
    else: return [(S,S,r,None)]+[x for j in o for x in solve(S+[j],r)]
    H=list(S)
    for j in o:
        v=attempt(S,H+[j],r,lev)
        if v is not None: H.append(j); u=v
    return [(S,H,r,u)]+[x for j in o if j not in H for x in solve(S+[j],r)]
if __name__=='__main__':
    t=time.time(); bad=[x for x,u,o in R0 if not o]
    with ThreadPoolExecutor(6) as ex_: Y=list(ex_.map(lambda x: solve([x[0]],x[1]),bad))
    print(time.time()-t,sum(map(len,Y))); F=[y for Z in Y for y in Z if y[3] is None]; print('fail',len(F))
    for f in F: print(f)
    pickle.dump(Y,open('plan4.pkl','wb')); print(Counter(len(y[0]) for Z in Y for y in Z),Counter(sum(len(mids(e)) for k,e in y[3]) for Z in Y for y in Z if y[3] is not None))
