# local configuration: face around w toggled + chosen triangles; count cycles on N[w]+P
import sys, itertools
def run(m,tris_extra,wt):
    # points: 'w', ('z',i), 'x1'.. each has corners 0..m-1, flag (pt,corner,side) side 0=start(cw end) 1=end(ccw end)
    omit={} ; 
    pts=['w']+[('z',i) for i in range(m)]
    P=set()
    for t in tris_extra:
        for (p,c) in t: 
            if p not in pts: P.add(p)
    pts+=sorted(P)
    b={};c={};a={}
    for p in pts:
        for j in range(m):
            b[(p,j,0)]=(p,j,1);b[(p,j,1)]=(p,j,0)
            c[(p,j,1)]=(p,(j+3)%m,0);c[(p,(j+3)%m,0)]=(p,j,1)
    nb={}
    for f in b: nb[f]=[b[f],c[f]]
    def rem(f,g): nb[f].remove(g); nb[g].remove(f)
    def add(f,g): nb[f].append(g); nb[g].append(f)
    for i in range(m):
        z=('z',i)
        rem((z,m-2,1),(z,1,0))
        # a edge outer triangle z_i z_{i+1}: z_i flag corner m-2 end (edge to z_{i+1}); z_{i+1}: corner1 start (edge to z_i)
        add((z,m-2,1),(('z',(i+1)%m),1,0))
    def tri(t): # three (pt,corner) ccw. edge p->q: p's corner start edge goes to next ccw vertex? 
        # ccw triangle p,q,s: at p interior ccw from edge pq to edge ps: start=edge to q, end=edge to s
        for k in range(3):
            p=t[k];q=t[(k+1)%3]
            rem((p[0],p[1],0),(p[0],p[1],1))
            add((p[0],p[1],0),(q[0],q[1],1))
    for t in tris_extra: tri(t)
    for i in wt: # w,z_i,z_{i+1}: ccw. w corner i ; z_i corner m-1: start=z_{i+1}, end=w ; z_{i+1} corner 0 start=w,end=z_i
        tri([('w',i),(('z',i),m-1),(('z',(i+1)%m),0)])
    seen=set();n=0
    for f in nb:
        if f in seen: continue
        n+=1;g=f;st=[f];seen.add(f)
        while st:
            g=st.pop()
            for h in nb[g]:
                if h not in seen: seen.add(h);st.append(h)
    return n
if __name__=="__main__":
  for m in [8,10,14,16,20,22,26,28,32]:
    # at z0: e_2..e_{m-2} outer neighbours; triangle (z0,e_j,e_{j+1}) = z0 corner j (2<=j<=m-3), ccw z0,e_j,e_{j+1}
    good=[]
    for j in range(2,m-3):
        # triangles corner j, j+1 at z0; shared vertex X=e_{j+1}: its corners: around X: ccw edges... triangle(z0,ej,X): X corner between z0(start) and ej(end); triangle (z0,X,e_{j+2}): X corner start e_{j+2}, end z0 
        t1=[(('z',0),j),('A',0),('X',0)]   # X start edge = next ccw = z0
        t2=[(('z',0),j+1),('X',m-1),('B',0)] # X: start=B,end=z0
        for i in range(m):
            if run(m,[t1,t2],[i])==1: good.append((j,i))
    print(m,len(good),good[:40], run(m,[],[]))
