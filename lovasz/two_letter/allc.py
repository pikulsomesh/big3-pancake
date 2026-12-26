# Usage: python3 allc.py   in a directory with output files *.txt of tl run with verbose 1
# Counts all sides with |bc|, |ac| >= 5 by overlap and K, each signature once over all files.
import re,glob
from collections import Counter
sg={}
for f in glob.glob('*.txt'):
    for x in open(f):
        if x.startswith(('PRI N=','SEC N=','N=')) and ' sig' in x:
            h={k:int(v) for k,v in re.findall(r'(\w+)[= ](\d+)',x.split(' sig')[0])}
            if h['m']<5 or h['l']<5: continue
            ov=2*h['m']//h['d']
            if ov==1: h['K']=1
            if 'K' not in h: continue
            k=x.split('sig')[1].strip()
            if k not in sg or h['classes']>sg[k]['classes']: sg[k]=h
T=Counter()
for h in sg.values():
    o=2*h['m']//h['d']; g='ov1' if o==1 else 'K1 ov2' if h['K']==1 else 'K>1'
    r='none' if not h['classes'] else 'all good' if h['good']==h['classes'] else 'some' if h['good'] else 'all bad'
    T[g,r]+=1;T[g,'classes']+=h['classes'];T[g,'goodclasses']+=h['good']
    if o==1:
        T['ov1 m=%s'%(h['m'] if h['m']<8 else '8+'),r]+=1
        for q in('N','v','m','L'):T['ov1max',q]=max(T['ov1max',q],h[q] if h['classes'] else 0)
        if r=='none':print('none',h,k[:0])
        elif h['v']<=5*h['d'] : T['ov1 small v/d<=5',r]+=1
    if g=='K1 ov2' and 'good'!=r[-4:] : print(r,{q:h[q] for q in('N','m','l','v','d','L')})
for k,v in sorted(T.items()):print(k,v)
