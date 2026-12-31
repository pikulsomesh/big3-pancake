#!/usr/bin/env python3
"""Checked/SixF*.lean: tables and forests for the finite groups with (abacac)^2 = 1.  Usage: python3 sixfin.py BIN OUT"""
import random, subprocess, sys
from certs import *
BIN, OUT = sys.argv[1:3]; GEN[0] = BIN + '/gen'
W0 = 'abacacabacac'; P = ['', 'ab', 'abac', 'abacac', 'abacacab', 'abacacabac']
dw = lambda y: 'bc' * (y // 2) + 'b' * (y % 2)
def digits(n):
    s = '%x' % n; return tuple(int(x, 16) for x in s.zfill(3 if len(s) < 4 else 4))
cyc = lambda n: W(digits(n))
lst = lambda w: '[' + ', '.join(str('abc'.index(x)) for x in w) + ']'
llst = lambda L: '[' + ',\n  '.join(lst(w) for w in L) + ']'
def forest(tab, z, seed):
    """triples that each add two new points; the search picks the point with the fewest choices"""
    N = len(tab); f = lambda w, x=0: x if not w else f(w[1:], tab[x]['abc'.index(w[0])])
    perm = lambda w: tuple(f(w, x) for x in range(N))
    seen = {tuple(range(N)): ''}; q = [tuple(range(N))]        # all elements with a shortest word
    for p in q:
        for g in range(3):
            r = tuple(tab[y][g] for y in p)
            if r not in seen: seen[r] = seen[p] + 'abc'[g]; q.append(r)
    T = {}
    for p in q:
        w = seen[p]; t = (f(w), f('a' + w), f('ab' + w)); k = frozenset(t)
        T.setdefault(k, {}).setdefault(t[0], w)
    rnd = random.Random(seed); at = [[] for _ in range(N)]
    for k in T:
        for x in k: at[x].append(k)
    for tries in range(200000):
        old = set(z); S = []
        while len(old) < N:
            best = None
            for x in range(N):
                if x in old: continue
                c = [k for k in at[x] if len(k & old) == 1]
                d = [k for k in at[x] if len(k & old) <= 1]
                if not d: best = None; break
                if c and (best is None or (len(d), len(c)) < best[0] or ((len(d), len(c)) == best[0] and rnd.random() < .5)): best = ((len(d), len(c)), c)
            if best is None: break
            k = rnd.choice(best[1]); x = rnd.choice(sorted(k - old)); S.append(T[k][x]); old |= k
        if len(old) == N: return S, len(seen), tries
    return None
def table(name, R, mode, wraps):
    D = subprocess.run([BIN + '/table', '7', '7', 'b,c'] + R, capture_output=True, text=True).stdout.split('\n')
    N, q = int(D[0]), int(D[1]); r, b, nd, ns = map(int, D[2].split()); TT, S, rho, _ = (int(x, 16) for x in D[3:7])
    t = list(map(int, D[7].split())); recs, s = records(S, b, ns); k = 0; rows = []
    for i in range(3 * N):
        n = 1 + s[k]; rows.append(s[k:k + n]); k += n
    tab = [t[3 * i:3 * i + 3] for i in range(N)]
    f = lambda w, x=0: x if not w else f(w[1:], tab[x]['abc'.index(w[0])])
    z = [f(p[::-1]) for p in P]; assert len(set(z)) == 6
    F, order, tries = forest(tab, z, 1)
    # a word for each orbit of <b, c> on the other rows
    word = {0: ''}; o = [0]
    for x in o:
        for g in range(3):
            if tab[x][g] not in word: word[tab[x][g]] = word[x] + 'abc'[g]; o.append(tab[x][g])
    reps, got = [], {0}
    for x in o:
        if x not in got: reps.append(word[x]); got |= {f(dw(y), x) for y in range(14)}
    nf = nd + ns; L = [w for r0 in reps for w in (r0 + dw(y)[::-1] for y in range(14)) if len(w) % 2 == 0]
    print(name, 'order', order, 'rows', N, 'facts', nf, 'forest after', tries, 'reps', len(reps), flush=True)
    if mode == 'cd':
        cs = many(lambda w: cd(gen(7, 7, R + [w], None, 'd', 30000)), L)
        col = f'theorem {name}_rep : ∃ cs, runL 7 7 {name}_R ((repL {name}_reps).map fun w => [w]) cs = true := ⟨[\n' + ',\n'.join(cs) + '], by decide +kernel⟩\n'
    else:
        cs = many(lambda w: parts(gen(7, 7, R + [w], 'bc', 'e', 30000)), L)
        col = f'theorem {name}_rep : bcL {name}_R (repL {name}_reps) [\n' + ',\n'.join(f'⟨{A}, {n}, {S}⟩' for A, n, S, _ in cs) + '] = true := by decide +kernel\n'
    open(f'{OUT}/Checked/{name}.lean', 'w').write(f'''import OrderFiveSeven.FinForest

/-! The table for the cosets of `⟨b, c⟩` in a group with {order} elements, and a forest around the six points.
Written by `certificates/sixfin.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

open OrderFive

def {name}_R : List (List ℕ) := {llst(R)}
def {name}_T : Data := ⟨⟨{r}, {b}, {nd}, {nf}, {fields([TT >> ((2 * r + 2) * i) & ((1 << (2 * r + 2)) - 1) for i in range(nf)], 2 * r + 2)},
  {blocks(recs, b)}⟩, {blocks(rows, b)}, {N}, {q}, {fields([rho >> (r * i) & ((1 << r) - 1) for i in range(N)], r)}, {fields(t, q)}⟩
def {name}_S : List (List ℕ) := {llst(F)}
def {name}_reps : List (List ℕ) := {llst(reps)}

open Facts in
theorem {name}_ok : FinC {name}_T {name}_R {name}_S {name}_reps :=
  have h1 : all {name}_T.defOk {name}_T.nd 0 = true := by decide +kernel
  have h2 : all ({name}_T.stepsOk (OrderSix.base 7 7 ++ {name}_R) [[1], [2]]) (({name}_T.nf - {name}_T.nd + 31) / 32) 0 = true := by decide +kernel
  have h3 : all {name}_T.rowsOk ((3 * {name}_T.N + 31) / 32) 0 = true := by decide +kernel
  have h4 : all {name}_T.invOk {name}_T.N 0 = true := by decide +kernel
  finC ⟨⟨all_of h1, all_of h2⟩, by decide +kernel, all_of h3, all_of h4⟩ (by decide +kernel)

{col}
end OrderFiveSeven
''')
r = [('SixF24', ['abcbcbabcbcb'], 'ed'), ('SixF72', [cyc(8774)], 'cd'), ('SixF156a', [cyc(13402)], 'cd'),
     ('SixF156b', [cyc(1365), cyc(26214)], 'cd'), ('SixF156c', [cyc(17476), cyc(11308)], 'cd')]
for n, R, mode in r: table(n, [W0] + R, mode, None)

# the words that cannot hold together with (abacac)^2 = 1
HEAD = """import OrderFiveSeven.FinForest

/-! Relations that cannot hold together with `(abacac)² = 1`. Written by `certificates/sixfin.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

"""
import re
src = open(OUT + '/Checked/Short77.lean').read()
e1 = [int(x) for x in re.search(r'def extra77.*?\[(.*?)\]', src, re.S)[1].split(',')]
e2 = [tuple(map(int, x)) for x in re.findall(r'\((\d+), (\d+)\)', re.search(r'def extraP77.*?:= \[(.*?)\]', src, re.S)[1])]
X = [[n] for n in e1 if n not in (8774, 10888, 9898, 13402)] + [list(p) for p in e2 if p not in ((22359, 40349), (15163, 40349), (1365, 26214), (17476, 11308))]
s = HEAD + 'theorem exX_ok : ∃ cs, runL 7 7 [sixW] exX cs = true := ⟨[\n' + ',\n'.join(many(lambda p: cd(gen(7, 7, [W0] + [cyc(n) for n in p], None, 'd', 30000)), X)) + '], by decide +kernel⟩\n\n'
O = [(x, y) for x in range(1, 14) for y in range(1, 14) if (x + y) % 2 == 0 and (x, y) != (5, 5)]
s += 'theorem ovL_ok : bcL [sixW] ovL [\n' + ',\n'.join('⟨%s, %s, %s⟩' % parts(gen(7, 7, [W0, 'a' + dw(x) + 'a' + dw(y)], 'bc', 'e', 30000))[:3] for x, y in O) + '] = true := by decide +kernel\n\n'
for i, p in enumerate([[10888], [9898], [22359, 40349], [15163, 40349]]):
    A, n, S, _ = parts(gen(7, 7, [W0] + [cyc(x) for x in p], cyc(8774), 'e', 60000))
    s += f'theorem to72_{i} : ∃ C : ED, C.ok 7 7 [sixW, {", ".join(f"cyc (dig {x})" for x in p)}] (cyc (dig 8774)) = true := ⟨⟨{A}, {n}, {S}⟩, by decide +kernel⟩\n\n'
open(f'{OUT}/Checked/SixX.lean', 'w').write(s + 'end OrderFiveSeven\n')
