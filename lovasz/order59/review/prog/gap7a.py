from states59 import *
v={x.split('|')[0]:x.strip().split('|')[1] for x in open('pv2')}
pr=lambda a,b:(v.get(f'2:{a}&2:{b}') or v.get(f'2:{b}&2:{a}'))
bad1=[p for p in W2 if why(B,fs([p]),fs(),LK['2'],0)];print('12:',bad1)
c2=cl(W2,lambda a,b:pr(a,b)[:4]!='excl');bad=[T for T in c2 if why(B,T,fs(),LK['2'],0)]
mn=sorted([T for T in bad if not any(U<T for U in bad)],key=lambda x:(len(x),sorted(x)));print('minimal',len(mn))
for x in mn:
    if len(x)>1:print(sorted(x),why(B,x,fs(),LK['2'],0),[pr(a,b) for a,b in itertools.combinations(sorted(x),2)])
sys.argv=['x','95'];g={};exec(SRC,g);rels,sw=g['rels'],g['sw']
T2=[x[0] for x in RD('T_5_9_2.out') if x[2][:4]=='open' or 'overlap' in x[2] or x[2][:4]=='fini'];print(len(T2),T2)
g5={};sys.argv=['x','59'];exec(SRC,g5)
# all T2 words that give no contradiction besides overlap
al=[g5['word'](y) for y in g5['T'][2]];ov=[w for w in al if not next(x for x in RD('T_5_9_2.out') if x[0]==w)[2].startswith('excluded: |') and 'a=b' not in next(x for x in RD('T_5_9_2.out') if x[0]==w)[2]] if set(al)=={x[0] for x in RD('T_5_9_2.out')} else None;print('T2 words left',ov)
with open('g7.in','w') as f:
    for w in al:
        f.write(f'{w}/|{sw(w)}\n')
        for x in mn:f.write(f"{w}/{'+'.join(sorted(x))}|{sw(w)};{';'.join(r for r in rels(sorted(x)) if r)}\n")
