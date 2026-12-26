import sys,pynauty
n=int(sys.argv[1]); seen={}
for l in open(f"out_{n}"):
    p=l.split(); E=[tuple(map(int,e.split('-'))) for e in p[6].split(',')]
    adj={i:[] for i in range(n)}
    for a,b in E: adj[a-1].append(b-1)
    g=pynauty.Graph(n,adjacency_dict=adj); c=pynauty.certificate(g)
    if c in seen: continue
    gens,m,e,_,_=pynauty.autgrp(g); seen[c]=1
    sz=round(m*10**e)
    if sz<=4000:
        print(f'T({n},{p[1]},{p[2]},{p[3]},{p[5]},{sz},{[[x+1 for x in s] for s in gens]});'.replace(' ',''))
print("#",n,"distinct",len(seen),file=sys.stderr)
