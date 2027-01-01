from hx import *
import ast
LX={l.split(' [')[0]:ast.literal_eval(l[l.index('bad')+4:]) for l in open('m/lpx.out') if 'bad' in l}
PER={'C4':('bcc',4),'D4':('bccc',4),'B7':('bc',7)}
six='abacacabacac'
if __name__=='__main__':
    for n in ('D4','C4'):
        xs=PER[n][0]*PER[n][1]; R=[''.join('a'+y for y in xs)]
        for x in LX[n]:
            z=ct.ct(R+[x],[],(3000,30000,300000),rs=True); s=None
            if not z: s=next((g for l in (3000,30000,300000) for g in [ct.tr(R+[x],six,'e',l)] if g),None)
            print(n,x,z and z[:30],z and len(z),s and len(s),flush=True)
    k=9
    for l in (9,13):
        (i,r,_),(j,q,_)=A[k],A[l]; P=rels([WD[i]])+[r]+[ct.sw(x) for x in rels([WD[j]])+[q]]; t7=''.join('a'+y for y in 'bc'*7)
        print(l,'t7',len(ct.tr(P,t7,'e',300000) or ''))
        for x in LX['B7']:
            z=ct.ct(P+[t7,x],[WD[i],ct.sw(WD[j])],(3000,30000,300000),rs=True); print(x,z and z[:30],z and len(z),flush=True)
