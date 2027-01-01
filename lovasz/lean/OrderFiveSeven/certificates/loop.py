#!/usr/bin/env python3
"""Checked/Loop_*.lean: certificates for the short loops of LoopPts.lean.  Usage: python3 loop.py BIN OUT NAME [NAME ...]"""
import sys
from certs import *
dw = lambda y: 'bc' * (y // 2) + 'b' * (y % 2)
ev2 = lambda w: len(w) % 2 == 0
num = lambda w: '[' + ', '.join(str('abc'.index(x)) for x in w) + ']'
W1 = lambda xs: ''.join('a' + x for x in xs)
# name: (period, repetitions, more relations, exceptions)
LOOPS = {
    'B3': ('bc', 3, [], []), 'B4': ('bc', 4, [], []), 'C2': ('bcbcc', 2, [], []), 'C4': ('bcc', 4, [], []), 'D3': ('bccc', 3, [], []),
    'E2': ('bcbcccc', 2, [], []), 'F2': ('bccbccc', 2, [], []), 'G2': ('bccbcccc', 2, [], []), 'D4': ('bccc', 4, [], []), 'E4': ('bcccc', 4, [], []), 'F4': ('bccccc', 4, [], []), 'B7': ('bc', 7, [], [])}
def words(per, n):
    xs = per * n; L = len(xs); p = len(per); C = lambda i: i >= L or xs[i] == 'c'
    out = [i for i in range(1, L) if C(i - 1) and C(i)]
    P = [W1(xs[:i]) for i in range(L)]; A = P + [P[i] + 'ba' for i in out]
    pairs = [w for i in range(len(A)) for j in range(i + 1, len(A)) for y in range(14) for w in [A[i] + dw(y) + A[j][::-1]] if ev2(w)]
    isE = lambda i, j, y: (j == i + 1 and y == 0) or (j == i + 2 and y == 1 and not C(i)) or (i == 0 and ((j + 1 == L and y == 13) or (j + 2 == L and y == 12 and not C(j))))
    edges = [[w for j in range(i + 1, L) for y in range(14) if not isE(i, j, y) for z in range(14)
              for w in [P[i] + dw(y) + 'a' + dw(z)[::-1] + P[j][::-1]] if ev2(w)] for i in range(p)]
    return pairs, edges
def certs(name, lims=(3000, 30000, 100000)):
    per, n, R, X = LOOPS[name]; R = [W1(per * n)] + R; pairs, edges = words(per, n); bad = []
    def one(w):
        for l in lims:
            try: return cd(gen(7, 7, R + [w], None, 'd', l))
            except AssertionError: pass
        bad.append(w); return None
    return [[x for x in many(one, [w for w in L if w not in X]) if x] for L in [pairs] + edges], bad
HEAD = """import OrderFiveSeven.Chunks

/-! Certificates for the closed walk with the letters `%s`, %d times. Written by `certificates/loop.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

"""
def write(name, OUT, X=None, lim=900000):
    """X: words that are not excluded; None: the words without a certificate.  The parts are in files of their own."""
    per, n, R, X0 = LOOPS[name]; cs, bad = certs(name); X = bad + X0; files = []
    xs = '[' + ', '.join(str('abc'.index(x)) for x in per * n) + ']'; RL = '[' + ', '.join([f'wL {xs}'] + [num(r) for r in R]) + ']'
    lo = 'loop' + name; M = 40; P = []; Q = []
    for k, c in enumerate(cs):
        L = f'pairsU (lptA {xs})' if k == 0 else f'edgeU {xs} {k - 1}'; L = f'((({L}).filter (okP loop{name}_X)).map fun w => [w])'
        q = -(-len(c) // M); Q.append((L, q))
        P += [(f'theorem {lo}_{k}_{j} : ∃ cs, runL 7 7 {RL} (part {M} {L} {j}) cs = true := ⟨[\n' + ',\n'.join(c[M * j:M * j + M]) + '], by decide +kernel⟩\n\n') for j in range(q)]
    F = [[]]
    for t in P:
        if F[-1] and sum(map(len, F[-1])) + len(t) > lim: F.append([])
        F[-1].append(t)
    h = HEAD % (per, n); im = 'import OrderFiveSeven.Checked.Loop' + name
    open(f'{OUT}/Checked/Loop{name}_X.lean', 'w').write(h + f'/-- the exceptions -/\ndef loop{name}_X : List (List ℕ) := [' + ',\n  '.join(num(w) for w in X) + ']\n\nend OrderFiveSeven\n')
    for i, p in enumerate(F): open(f'{OUT}/Checked/Loop{name}_p{i}.lean', 'w').write(h.replace('import OrderFiveSeven.Chunks', im + '_X') + ''.join(p) + 'end OrderFiveSeven\n')
    s = ''.join(f"""theorem {lo}_{k} : ∃ cs, runL 7 7 {RL} {L} cs = true := runL_parts (n := {M}) (q := {q}) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [{', '.join(f'{lo}_{k}_{j}' for j in range(q))}]

""" for k, (L, q) in enumerate(Q))
    p = len(per)
    s += f"""theorem {lo} : LoopC {RL} loop{name}_X {xs} {p} := ⟨List.mem_cons_self .., by decide +kernel, by decide, by decide +kernel, {lo}_0, fun i hi => by
  interval_cases i
  exacts [{', '.join(f'{lo}_{k}' for k in range(1, p + 1))}]⟩
"""
    open(f'{OUT}/Checked/Loop{name}.lean', 'w').write(h.replace('import OrderFiveSeven.Chunks', '\n'.join(im + f'_p{i}' for i in range(len(F)))) + s + '\nend OrderFiveSeven\n')
    print(name, len(F), 'files', X)
if __name__ == '__main__':
    GEN[0] = sys.argv[1] + '/gen'
    if sys.argv[2] == '-':
        for n in sys.argv[3:]:
            cs, bad = certs(n); print(n, [len(c) for c in cs], sum(map(len, sum(cs, []))), 'bad', bad, flush=True)
    else:
        for n in sys.argv[3:]: write(n, sys.argv[2])
