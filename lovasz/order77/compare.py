# compare.py list: verdicts (excluded / finite with number of points / open) of the two programs, line by line.
# 'open' only means that a program stopped, so it never contradicts anything. Every verdict of the first program must be confirmed by the second.
import sys,re
f=sys.argv[1]
def rd(p):
    L=[]
    for x in open(p):
        if x[0]=='#' or not x.strip():continue
        y=x.rstrip('\n').split('\t');v=y[-1];q=re.match(r'finite, (order )?(\d+)',v)
        L.append((y[0],'excluded' if 'excluded' in v else f"finite {int(q[2])//(14 if q[1] else 1)}" if q else v))
    return L
A,B=rd(f'out/{f}.tsv'),rd(f'out/{f}.check2');assert [x for x,_ in A]==[x for x,_ in B]
bad=[(x,y) for x,y in zip(A,B) if x!=y and 'open' not in(x[1],y[1])];e1=[x[0] for x,y in zip(A,B) if x[1]=='open'!=y[1]];e2=[x[0] for x,y in zip(A,B) if y[1]=='open'!=x[1]]
# a finite line of in/closers.txt goes into in/finite.in, and check_groups.cpp enumerates this group with its own program
cl={x.strip() for x in open('in/closers.txt')};fin=[x for x in e2 if x in cl and dict(A)[x].startswith('finite')];e2=[x for x in e2 if x not in fin]
c={}
for _,v in A:c[v.split()[0]]=c.get(v.split()[0],0)+1
print(f'{f}: {len(A)} lines, {c}; second program: '+(f'DIFFERENT {bad}' if bad else 'confirms all' if not e2 else f'does not decide {len(e2)}: {e2}')+(f' except {fin}, finite, which check_groups.cpp confirms' if fin else '')+(f'; {len(e1)} open lines are decided by the second only' if e1 else ''))
sys.exit(1 if bad or e2 else 0)
