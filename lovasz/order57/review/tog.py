import sys
N=6
for K in('57','75'):
    J=[x.rstrip('\n').split(' | ') for x in open(f'jobs{K}.txt')];J=[x for x in J if x[1]!='open']
    J.sort(key=lambda x:x[0])
    n=3 if K=='57' else 1
    for i in range(n):
        open(f'j{K}_{i}.g','w').write('jobs:=[\n'+',\n'.join('["%s","%s",[%s]]'%(a,v,','.join('"%s"'%w for w in r.split())) for a,v,r in J[i::n])+'];;\n')
