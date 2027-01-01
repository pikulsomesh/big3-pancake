import re,glob,collections
A={}
for f in('t2/q.log','t2/q2.log'):
    for x in open(f):
        m=re.match(r'MG id(\d+) order (\d+) .*ov9 (\d+) key (\d+)',x)
        if m:A[m[4]]=(m[2],m[3],'t2id'+m[1])
B={}
for f in glob.glob('q?.log')+glob.glob('qq*.log')+['x11.log']:
    try:L=open(f)
    except:continue
    for x in L:
        m=re.match(r'MG id(\d+) order (\d+) .*bip (\w+) ov9 (\d+) key (\d+)',x)
        if m and m[3]=='true':B.setdefault(m[5],(m[2],m[4],[]))[2].append(int(m[1]))
print('author',len(A),collections.Counter((a,b) for a,b,_ in A.values()));print('mine',len(B))
T=collections.defaultdict(list)
for x in open('tab.log'):
    y=x.split();T[int(y[3][3:])].append(y[1])
print('author not mine',[A[k] for k in A if k not in B])
for k in B:
    if k not in A:
        print('MINE ONLY',B[k][:2]);[print('    ',i,n) for i in B[k][2] for n in T[i][:6]]
