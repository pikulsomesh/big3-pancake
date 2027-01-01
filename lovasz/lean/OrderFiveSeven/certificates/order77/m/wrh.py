# writes Checked/Hex*.lean (rows), Checked/Pair*.lean, Checked/WordsOut.lean
from hx import *
H=lambda doc,by,imp='OrderFiveSeven.Impossible':f'''import {imp}

/-! {doc} Written by `certificates/{by}`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

'''
RL=json.load(open('/tmp/lp/m/RL.json')); LI=[RL.index(x) for x in R1]   # python index -> Lean index
def chunks(L,lim):
    o=[[]]; n=0
    for k,x in L:
        if o[-1] and n+len(x)>lim: o.append([]); n=0
        o[-1].append((k,x)); n+=len(x)
    return o
def rows(D,name,fn,doc,ks,lim=2500000,each=400000):
    C=chunks(D,lim); names=[]
    for f,c in enumerate(C):
        s=H(doc,'impossible.py')
        for g,d in enumerate(chunks(c,each)):
            n=f'{name}{f}_{g}'; names.append(n)
            s+=f'def {n}K : List {ks} := ['+', '.join(str(k) for k,_ in d)+f']\ntheorem {n} : ∃ cs, {fn} {n}K cs = true := ⟨[\n'+',\n'.join(x for _,x in d)+'], by decide +kernel⟩\n\n'
        open(f'{OFS}Checked/{name}{f}.lean','w').write(s+'end OrderFiveSeven\n')
    return len(C),names
if __name__=='__main__':
    D=pickle.load(open('m/hx.pkl','rb'))
    print(rows(sorted(((k[0],LI[k[1]]),v) for k,v in D.items() if v),'Hex','rowsOk','A word is a power of `t` and a relation holds: certificates that this is impossible.','(ℕ × ℕ)'))
