#!/usr/bin/env python3
"""The relations with 3 or 4 letters a (Short.lean), from the list relations.txt.
Usage: python3 short.py BIN OUT, where BIN has the program `gen`, and OUT is the folder OrderFiveSeven."""
import itertools, sys
BIN, OUT = sys.argv[1:3]
from certs import *
GEN[0] = BIN + '/gen'
D = OUT + '/'
HERE = os.path.dirname(os.path.abspath(__file__))
num = lambda r: int(''.join('%x' % y for y in r), 16)
key = lambda m, h: 256 * h[0] + 16 * h[1] + h[2]
H='import OrderFiveSeven.%s\n\n/-! %s Written by `certificates/short.py`. -/\n\nset_option maxRecDepth 100000\n\nnamespace OrderFiveSeven\n\n'
def wrap(L,n=110):
    out=[];cur=''
    for x in L:
        if len(cur)+len(x)>n: out.append(cur);cur=''
        cur+=x+', '
    out.append(cur); return '\n  '.join(x.rstrip() for x in out).rstrip(', ').rstrip(',')

def digits(n):
    s = '%x' % n; return tuple(int(x, 16) for x in s.zfill(3 if len(s) < 4 else 4))
def data(side):
    f = {L.split()[1]: L.split()[2:] for L in open(HERE + '/relations.txt') if L.startswith(side)}
    live = [digits(int(x)) for x in f['open']]
    return [digits(int(x)) for x in f['excluded']], live, [tuple(live[int(i)] for i in p.split('-')) for p in f['pairs']]
def find(l, m, rs):                   # small tables first
    for lim in (1500, 8000, 30000, 200000):
        try: return gen(l, m, rs, None, 'd', lim)
        except AssertionError: pass
    raise SystemExit(f'not found {l} {m} {rs}')
def hits(m, live):                    # the places z, e, f of Cut.lean that lead to each open relation
    mul = lambda x, y: 2 * ((x // 2 + (y // 2 if x % 2 == 0 else m - y // 2)) % m) + (x + y) % 2
    inv = lambda x: x if x % 2 else 2 * ((m - x // 2) % m)
    def canon(l):
        r = [inv(y) for y in reversed(l)]
        return min(tuple(z[i:] + z[:i]) for z in (list(l), r) for i in range(len(l)))
    def red(l):
        l = list(l)
        while 1:
            n = len(l)
            if 0 in l:
                i = l.index(0); l = l[i:] + l[:i]
                if n == 1: return True, l
                if n == 2: return False, [l[1]]
                l = l[2:-1] + [mul(l[-1], l[1])]
            elif 1 in l and n >= 2:
                i = l.index(1); l = l[i:] + l[:i]
                l = [mul(1, mul(l[1], 1))] if n == 2 else [mul(1, l[1])] + l[2:-1] + [mul(l[-1], 1)]
            else: return True, l
    N = 2 * m; hit = {r: set() for r in live}
    for z, e, f, y in itertools.product(range(N), range(N - 1), range(N - 1), range(N)):
        if z == 0 and e == f: continue
        l = ([] if e == N - 2 else [inv(e + 2)]) + [z] + ([] if f == N - 2 else [f + 2]) + [y]
        if (sum(l) + len(l)) % 2: continue
        ok, q = red(l)
        if ok and len(q) > 2 and canon(q) in hit: hit[canon(q)].add((z, e, f))
    return hit
def cliques(live, two):               # the largest sets of open relations without an impossible pair
    ix = {r: i for i, r in enumerate(live)}; bad = {frozenset(p) for p in two}
    adj = {r: {q for q in live if q != r and frozenset((q, r)) not in bad} for r in live}; C = []
    def bk(R, P, X):
        if not P and not X: C.append(R); return
        u = max(sorted(P | X, key=ix.get), key=lambda v: len(adj[v] & P))
        for v in sorted(P - adj[u], key=ix.get): bk(R | {v}, P & adj[v], X & adj[v]); P = P - {v}; X = X | {v}
    bk(frozenset(), set(live), set()); return C
for side,l,m in(('75',7,5),('57',5,7)):
    one, live, two = data(side); hit = hits(m, live)
    one = dict(zip(one, many(lambda r: find(l, m, [W(r)]), one)))
    two = dict(zip(two, many(lambda p: find(l, m, [W(p[0]), W(p[1])]), two)))
    C = cliques(live, two)
    # chunks
    ch=[];cur=[];sz=0
    for r in sorted(one,key=lambda r:(len(r),r)):
        if sz>450000: ch.append(cur);cur=[];sz=0
        cur.append(r);sz+=len(one[r])
    ch.append(cur)
    for i,c in enumerate(ch):
        s=H%('Relations',f'Certificates for excluded relations, |ac| = {l}, |bc| = {m}.')
        s+=f'def ex{side}_{i} : List ℕ := [{wrap([str(num(r)) for r in c])}]\n\ntheorem ex{side}_{i}_ok : ∃ cs, runL {l} {m} [] (codes ex{side}_{i}) cs = true := ⟨[\n'
        s+=',\n'.join(cd(one[r]) for r in c)+'], by decide +kernel⟩\n\nend OrderFiveSeven\n'
        open(D+f'Checked/One{side}_{i}.lean','w').write(s)
    ix={r:i for i,r in enumerate(live)}
    P=sorted(two,key=lambda p:(ix[p[1]],ix[p[0]]))
    ch2=[];cur=[];sz=0
    for r in P:
        if sz>450000: ch2.append(cur);cur=[];sz=0
        cur.append(r);sz+=len(two[r])
    ch2.append(cur)
    for i,c in enumerate(ch2):
        s=H%('Relations',f'Certificates for excluded pairs of relations, |ac| = {l}, |bc| = {m}.')
        s+=f'def two{side}_{i} : List (ℕ × ℕ) := [{wrap(["(%d, %d)"%(num(p[0]),num(p[1])) for p in c])}]\n\ntheorem two{side}_{i}_ok : ∃ cs, runL {l} {m} [] (codes2 two{side}_{i}) cs = true := ⟨[\n'
        s+=',\n'.join(cd(two[r]) for r in c)+'], by decide +kernel⟩\n\nend OrderFiveSeven\n'
        open(D+f'Checked/Two{side}_{i}.lean','w').write(s)
    V,E={7:(10,2),5:(4,2)}[m]
    mask=lambda c:sum(1<<ix[r] for r in c)
    s='import OrderFiveSeven.Short\n'+''.join(f'import OrderFiveSeven.Checked.One{side}_{i}\n' for i in range(len(ch)))+''.join(f'import OrderFiveSeven.Checked.Two{side}_{i}\n' for i in range(len(ch2)))
    s+=f'\n/-! The relations with 3 or 4 letters `a` for |ac| = {l}, |bc| = {m}. Written by `certificates/short.py`. -/\n\nset_option maxRecDepth 100000\n\nnamespace OrderFiveSeven\n\n'
    ex=sum(1<<num(r) for r in one)
    s+=f'def tab{side} : Tab where\n  ex := {ex:#x}\n  opens := [{wrap(["(%d, [%s])"%(num(r),", ".join(str(key(m,h)) for h in sorted(hit[r]))) for r in live])}]\n'
    s+=f'  no := [{wrap(["[%s]"%", ".join(str(ix[p[0]]) for p in P if p[1]==r) for r in live])}]\n'
    s+=f'  cliques := [{wrap([str(mask(c)) for c in sorted(C,key=lambda c:-len(c))])}]\n\n'
    A=' ++ '.join(f'ex{side}_{i}' for i in range(len(ch))); A2=' ++ '.join(f'two{side}_{i}' for i in range(len(ch2)))
    s+=f'''theorem ex{side}_eq : tab{side}.ex = bits ({A}) := by decide +kernel

/-- the pairs of numbers of `tab{side}.no` -/
def pairs{side} : List (ℕ × ℕ) :=
  (List.range tab{side}.no.length).flatMap fun j => (tab{side}.no.getD j []).map fun i =>
    ((tab{side}.opens.getD i (0, [])).1, (tab{side}.opens.getD j (0, [])).1)
theorem pairs{side}_eq : pairs{side} = {A2} := by decide +kernel

theorem tab{side}_ex (n : ℕ) (h : bit tab{side}.ex n = true) : ∃ C, CD.ok {l} {m} [cyc (dig n)] C = true := by
    rw [bit_eq, ex{side}_eq, testBit_bits] at h
    try simp only [List.mem_append, or_assoc] at h
    have key : ∀ {{L : List ℕ}}, (∃ cs, runL {l} {m} [] (codes L) cs = true) → n ∈ L → ∃ C, CD.ok {l} {m} [cyc (dig n)] C = true :=
      fun h h' => exists_cert h (List.mem_map_of_mem (f := fun n => [cyc (dig n)]) h')
    rcases h with {' | '.join(['h']*len(ch)) if len(ch)>1 else 'h'}
    exacts [{', '.join(f'key ex{side}_{i}_ok h' for i in range(len(ch)))}]

theorem tab{side}_no (j i : ℕ) (h : i ∈ tab{side}.no.getD j []) :
    ∃ C, CD.ok {l} {m} [cyc (dig (tab{side}.opens.getD i (0, [])).1), cyc (dig (tab{side}.opens.getD j (0, [])).1)] C = true := by
    have h1 : ((tab{side}.opens.getD i (0, [])).1, (tab{side}.opens.getD j (0, [])).1) ∈ pairs{side} := by
      unfold pairs{side}
      refine List.mem_flatMap.2 ⟨j, List.mem_range.2 ?_, List.mem_map.2 ⟨i, h, rfl⟩⟩
      by_contra h2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h2)] at h; simp at h
    generalize (tab{side}.opens.getD i (0, [])).1 = x at h1 ⊢
    generalize (tab{side}.opens.getD j (0, [])).1 = y at h1 ⊢
    rw [pairs{side}_eq] at h1
    try simp only [List.mem_append, or_assoc] at h1
    have key : ∀ {{L : List (ℕ × ℕ)}}, (∃ cs, runL {l} {m} [] (codes2 L) cs = true) → ∀ {{x y}}, (x, y) ∈ L →
        ∃ C, CD.ok {l} {m} [cyc (dig x), cyc (dig y)] C = true :=
      fun h x y h' => exists_cert h (List.mem_map_of_mem (f := fun p : ℕ × ℕ => [cyc (dig p.1), cyc (dig p.2)]) h')
    rcases h1 with {' | '.join(['h1']*len(ch2)) if len(ch2)>1 else 'h1'}
    exacts [{', '.join(f'key two{side}_{i}_ok h1' for i in range(len(ch2)))}]

theorem tab{side}_tab : allN {2*m} (tabOk {m} tab{side}) = true := by decide +kernel
theorem tab{side}_cov : cov tab{side}.cliques (tab{side}.no.map bits) tab{side}.opens.length
    (Nat.sub (Nat.shiftLeft 1 tab{side}.opens.length) 1) = true := by decide +kernel
theorem tab{side}_cl : tab{side}.cliques.all (cliqueOk {m} tab{side} {V} {E}) = true := by decide +kernel

theorem tab{side}_ok : TabOk {l} {m} tab{side} {V} {E} :=
  ⟨tab{side}_ex, tab{side}_no, fun _ hz => allN_spec tab{side}_tab hz, tab{side}_cov, List.all_eq_true.1 tab{side}_cl⟩

end OrderFiveSeven
'''
    open(D+f'Checked/Short{side}.lean','w').write(s)
    print(side,len(ch),len(ch2))
