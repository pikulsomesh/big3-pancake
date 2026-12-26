# Usage: python3 both.py out1.txt ...   (output of tl with BOTH=1 and verbose 1)
# Tallies unordered pairs {side (a,b,c), side (b,a,c)}, then single sides, each signature counted once.
# "ovN" here is |D n aDa| / |K|, which is 1 or 2. NEITHER lines: no good loop on either side, K = 1 on one of them.
import sys,re
from collections import Counter
seen=set();C=Counter();side={}
def flush(p):
    if not p: return
    if len(p)<2: C['one side only']+=1;return
    k=tuple(sorted((x[1] for x in p)))
    if k in seen:return
    seen.add(k)
    st=[]
    for x in p:
        h=x[0];ov=h['d'];o=('K1' if h['K']==1 else 'K>1')+' ov'+str(2*h['m']//ov//h['K'])
        st.append((o,'none' if h['classes']==0 else 'good' if h['good'] else 'allbad'))
    st.sort();C[tuple(st)]+=1
    if not any(s[1]=='good' for s in st):
        if any('K1' in q[0] for q in st):print('NEITHER',p[0][2][:90])
        if any('K1' in q[0] for q in st):print('       ',p[1][2][:90])

        if any('K1' in q[0] for q in st): print('\n'.join(p[0][3][:3]))
S1=Counter();sg=set()
def one(h,k):
    if k in sg:return
    sg.add(k);ov=2*h['m']//h['d']//h['K'];S1[('K1' if h['K']==1 else 'K>1','ov/K=%d'%ov,'none' if h['classes']==0 else 'all good' if h['good']==h['classes'] else 'some' if h['good'] else 'all bad')]+=1;S1['classes K%s ov/K%d'%('1' if h['K']==1 else '>1',ov)]+=h['classes'];S1['Lmax']=max(S1['Lmax'],h['L'] if h['classes'] else 0);S1['vmax']=max(S1['vmax'],h['v'])
cur=[]
for f in sys.argv[1:]:
    cur=[]
    for x in open(f):
        if x[:3] in('PRI','SEC'):
            if x[:3]=='PRI':flush(cur);cur=[]
            h={k:int(v) for k,v in re.findall(r'(\w+)[= ](\d+)',x.split(' sig')[0])}
            cur.append((h,x.split('sig')[1],x.strip(),[]));one(h,x.split('sig')[1])
        elif cur and x[0]==' ': cur[-1][3].append(x.rstrip())
    flush(cur);
print(len(seen),'distinct unordered signatures')
for k,v in sorted(C.items(),key=str):print(k,v)
print('--- single sides, distinct signatures',len(sg))
for k,v in sorted(S1.items(),key=str):print(k,v)
