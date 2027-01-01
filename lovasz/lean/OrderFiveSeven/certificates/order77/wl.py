import re,sys
sys.path.insert(0,'/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/certificates')
L=open('/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/Data/Places77.lean').read()
m=l=7
tg={}
for x,u,v,t in re.findall(r'\| (\d|_), (\w+), (\w+) => \[([\d, \n]*)\]',L):
    tg[3 if x=='_' else int(x),u=='true',v=='true']=list(map(int,t.split(',')))
mm=re.search(r'def words77[^\[]*\[(.*?)\]\s*\n\s*\n|def words77.*',L,re.S)
def words():
    import glob
    for f in glob.glob('/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/Data/*.lean'):
        s=open(f).read(); i=s.find('def words77')
        if i>=0:
            s=s[i:]; s=s[s.index(':=')+2:]; j=s.find('\ndef'); s=s if j<0 else s[:j]
            return [''.join('abc'[int(c)] for c in re.findall(r'\d',w)) for w in re.findall(r'\[([\d, ]+)\]',s)]
WD=words()
nohex=[r for r in range(len(WD)) if all(r+2 not in tg[i,u,v] for i in(0,1) for u in(False,True) for v in(False,True))]
def okpt(s,i,x,H): return all(tg[x,bool(s),v][2*m*i+e]!=1 and tg[x,bool(s),v][2*m*i+e]-2 not in H for v in(False,True) for e in range(2*m))
def steps(H):
    E=[((s,2*j),(s,2*j+1),f'.B {s} {j}') for s in(0,1) for j in range(1,m if s else m-1)]
    E+=[((s,2*j+1),(s,2*j+2),f'.C {s} {j}') for s in(0,1) for j in range(1,m-1 if s else m-2) if all(okpt(s,i,x,H) for i in(2*j+1,2*j+2) for x in(2,3))]
    f1=okpt(1,2*m-1,2,H) and okpt(1,2,2,H); f2=all(okpt(0,2,x,H) for x in(2,3)) and okpt(0,2*m-3,2,H)
    return E,f1,f2
def comp(E,s):
    R={s};go=True
    while go:
        go=False
        for x,y,_ in E:
            if (x in R)!=(y in R): R|={x,y};go=True
    return R
if __name__=='__main__':
    print(len(WD),'nohex',len(nohex)); 
    for r in range(len(WD)):
        E,f1,f2=steps({r}); 
        ly=f1 and (1,13) in comp(E,(1,2)); lx=f2 and (0,11) in comp(E,(0,2))
        left={(s,i) for s in(0,1) for i in range(2,14 if s else 12)}; cs=[]
        E2=E+([((1,13),(1,2),'')] if f1 else [])+([((0,2),(0,11),'')] if f2 else [])
        while left: c=comp(E2,min(left)); cs.append(''.join('xy'[s]+str(i//2) for s,i in sorted(c) if i%2==0)); left-=c
        print(r,WD[r],'nohex' if r in nohex else 'HEX','liney' if ly else '','linex' if lx else '',cs)
