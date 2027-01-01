import sys; sys.argv=['x']
exec(open('/tmp/lp/m/i14.py').read().split("t=time.time()")[0].replace("n=int(sys.argv[1]);",""))
from compact import compact
OUT='/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/Checked/'
head='''import OrderFiveSeven.Coset

/-! A word is 1 in a finite group. Written by `certificates/finq.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OrderFiveSeven

'''
R=FM.MORE['I14']; num=FM.num; RL='['+',\n  '.join(num(w) for w in R)+']'
def f(n): return n,ct.wd(R,W[n],(300000,1000000,3000000))
with ThreadPoolExecutor(2) as e:
    for n,c in e.map(f,range(4)):
        k='ok2 {R} {w} ' 
        two='⟩, ⟨' in c
        st=f"∃ E F : ED, ok2 {RL} {num(W[n])} E F = true" if two else f"∃ C : WD, C.ok {RL} {num(W[n])} = true"
        open(OUT+f'FinI14_w{n}.lean','w').write(compact(head+f'theorem Fin_I14_w{n} : {st} := ⟨{c}, by decide +kernel⟩\n\nend OrderFiveSeven\n')); print(n,two,flush=True)
s=open(OUT+'FinI14.lean').read(); i=s.index('def Fin_I14_G : Data'); j=s.index('def Fin_I14_S :'); s=s[:i]+s[j:]
i=s.index('open Facts in\ntheorem Fin_I14_G_ok'); j=s.index('theorem Fin_I14_rep_0') ; s=s[:i]+s[j:]; open('/tmp/FinI14.base','w').write(s); print(s[s.index('theorem Fin_I14 {'):])
