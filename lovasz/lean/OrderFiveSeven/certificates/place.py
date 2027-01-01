#!/usr/bin/env python3
"""The places of the loop (Place.lean): the words u d x e v, their tags, and the reasons.
Usage: python3 place.py BIN OUT [SIDE], where BIN has the program `gen`, and OUT is the folder OrderFiveSeven, and
SIDE is 57, 75 or 77 (without it all three). Needs numpy.
The words that are equal in the triangle group are found with real matrices; Lean checks the result."""
import sys
from math import cos, pi
import numpy as np
BIN, OUT = sys.argv[1:3]
from certs import *
GEN[0] = BIN + '/gen'
D = OUT + '/'
rels = lambda p: ['c' + p + 'c' + p, 'aba' + p + 'aba' + p]           # p is a power of abac
# the words that can be powers of abac: O the bad ones, G the good ones
O57 = ['bcbacacabcbc', 'bcbacabcbc', 'abcbcacbca', 'abcbcbabcbca', 'abcbcbcacbcbca', 'abcbcbcbabcbcbca', 'abcbcbcbacabcbcbca']
G57 = ['bcbcbacabcbcbc', 'bcbcbcbacacbcbcb', 'abcbacabca', 'abcbcbacabcbca', 'abcbcbacacabcbca']
O75 = ['abcbcacbca', 'abcbcbabcbca', 'bcbacacabcbc', 'bcbacacacabcbc', 'bcbcacabcbcb', 'bcbacabcbc', 'abcbacacabca', 'abcbacacacabca']
G75 = ['abcbacabca', 'abcbcbacabcbca', 'abcbcbacacabcbca']
# |ac| = |bc| = 7: in each list first the words for which no coset table closed, then those that leave a finite group
O77 = [
    'abcbabca', 'abcbabcb', 'bcbabcbc', 'abcbcacbca', 'abcbcbabcbca', 'abcbcbabcbcb', 'abcbcbcacbcbca',
    'bcbcbcbcabcbca', 'bcbcbcbcbcabca', 'abcbcbcbabcbcbca', 'abcbcacb', 'bcbcacbcbc', 'abcbcbcacbcb',
    'bcbcbcbacbcbcb', 'abcbcbcbcbacbcbc', 'abcbcbcbcbcbacbc']
G77 = [
    'abcbacabca', 'bcbacabcbc', 'abcbacacabca', 'bcbacacabcbc', 'bcbcacacbcbc', 'abcbacacacabca',
    'abcbcbacabcbca', 'bcbacacacabcbc', 'bcbcbacabcbcbc', 'bcbcbcacacabca', 'abcbacacabcbcbcb',
    'abcbcbacacabcbca', 'abcbcbcacacbcbca', 'bcbcbacacabcbcbc', 'bcbcbacacacbcbca', 'bcbcbcacabcbcbcb',
    'abcbcbacacacabcbca', 'abcbcbcacacabcbcbc', 'abcbcbcbacabcbcbca', 'bcbcbacacacabcbcbc',
    'abcbcbcbacacabcbcbca', 'abcbcacabc', 'abcbcacacbca', 'abcbcbcacacb', 'bcbcacacabca', 'abcbacacacbcbc',
    'abcbcacacbcbcb', 'abcbcbcacacabc', 'bcacacabcbcbca', 'bcbcacabcbcbca', 'bcbcbcbacacbca',
    'abcbcbcbacacacbc', 'abcbcbcbacacbcbc', 'abcbcbcbcbacacbc', 'bcbcacacabcbcbca', 'abcbcbcbacacacbcbc']
def find(l, m, rs):                   # small tables first
    for lim in (3000, 30000, 200000, 1000000):
        try: return gen(l, m, rs, None, 'd', lim)
        except AssertionError: pass
    raise SystemExit(f'not found {l} {m} {rs}')
def refl(l,m):
    B=np.array([[1,-.5,-cos(pi/l)],[-.5,1,-cos(pi/m)],[-cos(pi/l),-cos(pi/m),1]])
    R={}
    for i,s in enumerate('abc'):
        M=np.eye(3); M[i,:]-=2*B[i,:]; R[s]=M
    return R
class Gp:
    def __init__(s,l,m): s.R=refl(l,m)
    def ev(s,w):
        M=np.eye(3)
        for x in w: M=M@s.R[x]
        return M
    def eq(s,A,B): return np.abs(A-B).max()<1e-5*(1+np.abs(A).max())
dw=lambda i:'bc'*(i//2)+'b'*(i%2)
mid=['','a','aca','acaca']
def placeW(x,u,v,d,e): return ('a' if u else '')+dw(d)+mid[x]+dw(e)+('a' if v else '')
gs = [[]]                             # words in c and aba, alternating
for n in range(1, 9):
    for st in (0, 1): gs.append([('c', 'aba')[(st + i) % 2] for i in range(n)])
def classify(l,m,words):
    G=Gp(l,m);D={}
    T=[(s,k,G.ev(('caba' if s else 'abac')*k)) for k in range(0,9) for s in(0,1)]
    Q=[]
    for r,p in enumerate(words):
        for g in gs:
            for inv in(0,1):
                w=p[::-1] if inv else p
                # w' * cs(g) * w * cs(g)^-1 = 1  -> w' = inverse
                c=''.join(g); full=c+w+c[::-1]
                Q.append((r,g,inv,full,G.ev(full[::-1])))
    out={}
    for x in range(4 if l==7 else 3):
        for u in(0,1):
            for v in(0,1):
                for d in range(2*m):
                    for e in range(1 if x==0 else 2*m):
                        w=placeW(x,u,v,d,e)
                        if len(w)%2: k=('odd',)
                        else:
                            M=G.ev(w);k=None
                            for s,kk,N in T:
                                if G.eq(M@N,np.eye(3)): k=('pw',s,kk);break
                            if not k:
                                for r,g,inv,full,N in Q:
                                    if G.eq(M,N): k=('rp',r,g,inv);break
                            if not k:k=('ex',)
                        out[x,u,v,d,e]=(w,k)
    return out
wl=lambda w:'['+','.join(str('abc'.index(x)) for x in w)+']'
def edw(l,m,w):
    if w: return ed(gen(l,m,[],w,'e',20000))
    A,_,_,_=parts(gen(l,m,[],'aa','e',20000)); return f'⟨{A}, 0, 0⟩'
def ed(line): A,n,S,_=parts(line); return f'⟨{A}, {n}, {S}⟩'
B=lambda b:'true' if b else 'false'
for l,m,P,Q in((7,5,O75,G75),(5,7,O57,G57),(7,7,O77,G77)):
    if sys.argv[3:] and f'{l}{m}' not in sys.argv[3:]: continue
    s=f'''import OrderFiveSeven.Place

/-! The words that can be powers of `abac` for |ac| = {l}, |bc| = {m}: numbers 0 to {len(P)-1} are the bad ones, and the tags
of all places. Written by `certificates/place.py`. -/

namespace OrderFiveSeven

def words{l}{m} : List (List ℕ) := [
  {(','+chr(10)+'  ').join(wl(w) for w in P+Q)}]

'''
    o = classify(l, m, P + Q); ex = [k for k in o if o[k][1][0] == 'ex']
    pl = dict(zip(ex, many(lambda k: find(l, m, rels(o[k][0])), ex)))
    tag=lambda k:{'ex':0,'odd':0,'pw':1}[k[0]] if k[0]!='rp' else k[1]+2
    xs=range((l+1)//2);cases=[(x,u,v) for x in xs for u in(0,1) for v in(0,1)]
    s+=f'def tags{l}{m} : ℕ → Bool → Bool → List ℕ\n'
    for x,u,v in cases:
        E=range(1 if x==0 else 2*m)
        s+=f'  | {x if x<xs[-1] else "_"}, {B(u)}, {B(v)} => ['+', '.join(str(tag(o[x,u,v,d,e][1])) for d in range(2*m) for e in E)+']\n'
    s+='\nend OrderFiveSeven\n'
    open(D+f'Data/Places{l}{m}.lean','w').write(s)
    def kind(k):
        w,c=o[k]
        if c[0]=='odd': return '.odd'
        if c[0]=='ex': return '.ex '+cd(pl[k])
        if c[0]=='pw': return f'.pw {B(c[1])} {c[2]} '+edw(l,m,w+('caba' if c[1] else 'abac')*c[2])
        p=(P+Q)[c[1]]; g=''.join(c[2]); full=w+g+(p[::-1] if c[3] else p)+g[::-1]
        return f'.rp {c[1]} [{", ".join(B(x=="c") for x in c[2])}] {B(c[3])} '+ed(gen(l,m,[],full,'e',20000))
    K=dict(zip(o,many(kind,list(o))))
    for x in xs:
        for u in (0,1):
            t=f'''import OrderFiveSeven.Data.Places{l}{m}

/-! The reasons for the tags of the words `u d x e v` with `x` number {x}. Written by `certificates/place.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

'''
            for v in(0,1):
                E=range(1 if x==0 else 2*m)
                t+=f'theorem place{l}{m}_{x}{u}{v} : ∃ ks, kindsOk {l} {m} words{l}{m} (tags{l}{m} {x} {B(u)} {B(v)}) (placesOf {m} {x} {B(u)} {B(v)}) ks = true := ⟨[\n'
                t+=',\n'.join(K[x,u,v,d,e] for d in range(2*m) for e in E)+'], by decide +kernel⟩\n\n'
            open(D+f'Checked/Place{l}{m}_{x}{u}.lean','w').write(t+'end OrderFiveSeven\n')
    t=''.join(f'import OrderFiveSeven.Checked.Place{l}{m}_{x}{u}\n' for x in xs for u in(0,1))+f'\n/-! All tags for |ac| = {l}, |bc| = {m}. -/\n\nnamespace OrderFiveSeven\n\ntheorem tags{l}{m}_ok : TagsOk {l} {m} words{l}{m} tags{l}{m} := by\n  intro x hx u v\n  norm_num at hx\n  interval_cases x <;> cases u <;> cases v\n  exacts ['+', '.join(f'place{l}{m}_{x}{u}{v}' for x,u,v in cases)+']\n\nend OrderFiveSeven\n'
    open(D+f'Checked/Place{l}{m}.lean','w').write(t)
