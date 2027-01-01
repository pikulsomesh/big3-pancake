from link import *
W1,W2,v=load(5,9)
for w in ('abacacacac','abcaca','bacacacabc'):
    B=Side(9,5,(w,));print(w,verdict(B,(w,),(),[],1));A=B.analyse((w,));
    if isinstance(A,str):continue
    X=A[0];xs=[z+B.D[i] for z,i in X];t='bacacacbacacac'.replace('b','B').replace('a','b').replace('B','a')
    t=sw('abcbcbcabcbcbc')
    R=rels([w])+[t]
    # what does the relation give for the order of t = abac ?
    for q in range(2,13):
        r=ex(9,5,[('k',R+['abac'*q])],3000000)['k']
        print('  t^%d'%q,r,end=';')
    print()
    o=subprocess.run(['./so','9','5','LINK','8000000','400000','60','6'],input=';'.join(R)+'|'+w+'|'+';'.join(xs)+'\n',capture_output=True,text=True).stdout.split('\n');L=[]
    for x in o:
        if '|' in x:
            fr,to,h,a,u=x.split('|');i,k,q=map(int,h.split(','));dd={}
            if i:dd['t']=i
            if k:dd[w]=k
            f=lambda y:(y[0],B.D.index(y[1:]));L.append(((w,),(),f(fr),f(to),dd,a,u))
    print('  links',len(L),verdict(B,(w,),(),[x[:5] for x in L],0),o[-2])
