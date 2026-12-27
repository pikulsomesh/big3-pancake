# compare.py l m list: verdicts (excluded / finite with number of points / open) of the two programs, line by line.
# 'open' only means that the program stopped, so it does not contradict anything. Every verdict of the first program must be confirmed.
import sys,re
l,m,f=sys.argv[1:];K=l+m
def rd(p):
    L=[]
    for x in open(p):
        if x[0]=='#' or not x.strip():continue
        y=x.rstrip('\n').split('\t');v=y[-1];q=re.match(r'finite, (order )?(\d+)',v)
        L.append((y[0],'excluded' if 'excluded' in v else f"finite {int(q[2])//(2*int(m)) if q[1] else q[2]}" if q else v))
    return L
A,B=rd(f'out/{K}/{f}.tsv'),rd(f'out/{K}/{f}.check2');assert [x for x,_ in A]==[x for x,_ in B]
bad=[(x,y) for x,y in zip(A,B) if x!=y and 'open' not in(x[1],y[1])];e1=[x[0] for x,y in zip(A,B) if x[1]=='open'!=y[1]];e2=[x[0] for x,y in zip(A,B) if y[1]=='open'!=x[1]]
c={}
for _,v in A:c[v.split()[0]]=c.get(v.split()[0],0)+1
print(f'{K} {f}: {len(A)} lines, {c}; second program: '+(f'DIFFERENT {bad}' if bad else 'same verdict for every line' if not e1+e2 else f'no contradiction; decided only by the second: {e1}; decided only by the first: {e2}'))
sys.exit(1 if bad or e2 else 0)
