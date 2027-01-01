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
    'E2': ('bcbcccc', 2, [], []), 'F2': ('bccbccc', 2, [], []), 'G2': ('bccbcccc', 2, [], []), 'D4': ('bccc', 4, [], []), 'B7': ('bc', 7, [], [])}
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
def write(name, OUT):
    per, n, R, X = LOOPS[name]; cs, bad = certs(name); assert not bad, (name, bad)
    xs = '[' + ', '.join(str('abc'.index(x)) for x in per * n) + ']'; RL = '[' + ', '.join([f'wL {xs}'] + [num(r) for r in R]) + ']'
    XL = '[' + ', '.join(num(w) for w in X) + ']'; lo = 'loop' + name; s = ''
    for k, c in enumerate(cs):
        L = f'pairsU (lptA {xs})' if k == 0 else f'edgeU {xs} {k - 1}'
        s += f'theorem {lo}_{k} : ∃ cs, runL 7 7 {RL} ((({L}).filter (okP {XL})).map fun w => [w]) cs = true := ⟨[\n' + ',\n'.join(c) + '], by decide +kernel⟩\n\n'
    p = len(per)
    s += f'''theorem {lo} : LoopC {RL} {XL} {xs} {p} := ⟨List.mem_cons_self .., by decide +kernel, by decide, by decide +kernel, {lo}_0, fun i hi => by
  interval_cases i
  exacts [{', '.join(f'{lo}_{k}' for k in range(1, p + 1))}]⟩
'''
    open(f'{OUT}/Checked/Loop{name}.lean', 'w').write(f'''import OrderFiveSeven.LoopPts

/-! Certificates for the closed walk with the letters `{per}`, {n} times. Written by `certificates/loop.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

{s}
end OrderFiveSeven
''')
if __name__ == '__main__':
    GEN[0] = sys.argv[1] + '/gen'
    if sys.argv[2] == '-':
        for n in sys.argv[3:]:
            cs, bad = certs(n); print(n, [len(c) for c in cs], sum(map(len, sum(cs, []))), 'bad', bad, flush=True)
    else:
        for n in sys.argv[3:]: write(n, sys.argv[2])
