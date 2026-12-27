#!/usr/bin/env python3
"""The places of the loop. Usage: python3 place.py BIN OUT, as groups.py. Writes OUT/Checked/Place{T0,T1,F0,F1}.lean."""
import math, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
BIN, OUT = sys.argv[1:3]
G = [[1, -math.cos(math.pi / 3), -math.cos(math.pi / 5)], [-math.cos(math.pi / 3), 1, -math.cos(math.pi / 5)], [-math.cos(math.pi / 5)] * 2 + [1]]
def mat(w):                      # the reflections of Δ, only used to find the reasons
    M = [[float(i == j) for j in range(3)] for i in range(3)]
    for g in w:
        k = 'abc'.index(g)
        for r in M:
            f = r[k]
            for j in range(3): r[j] -= 2 * f * G[k][j]
    return M
eq = lambda M, w: all(abs(x - y) < 1e-6 for r, s in zip(M, mat(w)) for x, y in zip(r, s))
PL = '''abcbcbacacbc bcacabcbca abcbcacabcbc bcbacacbca bcbabcba bcbcbcabca abcbcacabc bacacbca bcbcbcbacbca bcbcbacbcb
abcbcbacabcbca abcbcbabcbca abcbcacbca bcbacacabcbc abcbacabca bcbacabcbc'''.split()
dw = lambda y: 'bc' * (y // 2) + 'b' * (y % 2)
def gen(s):
    for lim in ('4000', '60000'):
        r = subprocess.run([BIN + '/gen', lim, 'e'], input=s + '\n', capture_output=True, text=True, check=True).stdout.strip()
        if r != 'FAIL': return r
    raise SystemExit(s)
B = {True: 'true', False: 'false'}
def reason(w):
    if len(w) % 2: return '.odd'
    if w == '': return '.pw false 0 ⟨1, 1, 0, 0, 0, 0, 0⟩'
    M = mat(w)
    for k in range(5):
        for neg in (False, True):    # w is the inverse of t^k or t^-k
            if eq(M, ('abac' if neg else 'caba') * k): return f'.pw {B[neg]} {k} ' + gen(f' > {w}' + ('caba' if neg else 'abac') * k)
    for r, q in enumerate(PL):
        for g in ([], [1], [0], [1, 0], [0, 1], [1, 0, 1], [0, 1, 0]):
            z = ''.join('c' if x else 'aba' for x in g)
            for s in (False, True):
                y = z + (q[::-1] if s else q) + z[::-1]
                if eq(M, y[::-1]): return f'.rp {r} [{", ".join(B[bool(x)] for x in g)}] {B[s]} ' + gen(f' > {w}{y}')
    return '.ex ' + gen(f'c{w}c{w} , aba{w}aba{w}')
def block(x, u, v):
    ws = [('a' if u else '') + dw(d) + ['', 'a', 'aca'][x] + dw(e) + ('a' if v else '') for d in range(10) for e in (range(10) if x else [0])]
    with ThreadPoolExecutor(4) as ex: ks = list(ex.map(reason, ws))
    m = 0 if x < 2 or u != v else 14 if u else 15       # W3 joins two points y, W4 two points x
    return f'theorem place{x}{int(u)}{int(v)} : ∃ ks, kindsOk {m} (placesOf {x} {B[u]} {B[v]}) ks = true := ⟨[\n' + ',\n'.join(ks) + '], by decide +kernel⟩\n\n'
for f, l in {'T0': [(0, 0), (1, 0)], 'T1': [(0, 1), (1, 1)], 'F0': [(2, 0)], 'F1': [(2, 1)]}.items():
    s = 'import OrderFive.Place\n\n/-! The places of the loop: the reasons. Written by `certificates/make.sh`. -/\n\nset_option maxRecDepth 100000\n\nnamespace OrderFive\n\n'
    for x, u in l:
        for v in (False, True): s += block(x, bool(u), v)
    open(f'{OUT}/Checked/Place{f}.lean', 'w').write(s + 'end OrderFive\n')
