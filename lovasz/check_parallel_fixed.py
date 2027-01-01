"""Runs the second construction of PARALLEL.md (section 4, the fixed number 735) in explicit groups and walks the result.
Usage: python3 check_parallel_fixed.py [seed] [seconds]
The groups are those of check_parallel.py, with M copies of every octagon. The page proves that a sparse set T of points
exists when M >= 735. Here T is chosen at random, point by point; that works for much smaller M already.
Every step uses the tables of the page, not a search over sets of octagons. Nothing here is part of the proof."""
import sys, random, time
from check_parallel import mul, order, closure, groups

def through(f, n):
    i, c = 0, 0
    while True:
        i = f(i); c += 1
        if i == 0: return c == n
        if c > n: return False

TURN = [1, 2, 3, 0, 4, 5, 6]; TURN2 = [0, 4, 2, 3, 5, 6, 1]
MASKS = [(3, 15), (14, 1), (1, 3), (6, 3), (14, 3), (13, 15), (11, 14), (2, 3), (14, 7), (7, 15), (7, 5)]
def four(m, n, i):
    for c in range(4):
        if m >> c & 1: i = TURN[i]
        if n >> c & 1: i = TURN2[i]
    return i

def run(a, b, c, M, limit=400, most=40000):
    x0 = mul(a, b)
    if order(a) != 2 or order(b) != 2 or order(c) != 2 or order(x0) != 4: return None
    z = mul(x0, x0); D = closure([b, c], 10**6)[0]
    if mul(mul(z, c), z) in D: return None
    R = closure([x0, mul(b, c)], limit)
    if R is None: return None
    idx, L = R; r0 = mul(b, c); e = order(r0); n = e * M
    if len(L) * n > most * 2: return None
    X = [idx[mul(q, x0)] for q in L]; rp = [list(range(len(L)))]
    Rr = [idx[mul(q, r0)] for q in L]
    for _ in range(e - 1): rp.append([Rr[q] for q in rp[-1]])
    fx = lambda g: (X[g[0]], g[1]); fr = lambda g, k=1: (rp[k % e][g[0]], (g[1] + k) % n)
    C = {(0, 0)}; st = [(0, 0)]
    while st:
        g = st.pop()
        for y in (fx(g), fr(g)):
            if y not in C: C.add(y); st.append(y)
    line = {}; nl = 0
    for g in C:
        if g not in line:
            y = g
            while y not in line: line[y] = nl; y = fr(y)
            nl += 1
    E = {(0, 0)}; st = [(0, 0)]
    while st:
        g = st.pop()
        for y in (fr(g), fx(fx(g))):
            if y not in E: E.add(y); st.append(y)
    one = (0, 0); caseA = fx(fr(fx(one))) in E
    x2 = lambda g: fx(fx(g)); x3 = lambda g: fx(fx(fx(g)))
    octs = lambda g: [g, fx(g), x2(g), x3(g)]
    def arms(g):                                          # the strands at g, all at the time 0
        if caseA: return octs(g)
        q = octs(fr(fx(g))); return octs(g) + [fr(y, -1) for y in q[1:]]
    Len = 2 * e + 1 if caseA else 3 * e + 2
    other = x2 if caseA else fx
    # the sparse set T
    comp = list(range(nl))
    def find(i):
        while comp[i] != i: comp[i] = comp[comp[i]]; i = comp[i]
        return i
    full = list(range(nl))
    def ffind(i):
        while full[i] != i: full[i] = full[full[i]]; i = full[i]
        return i
    for g in C: full[ffind(line[g])] = ffind(line[other(g)])
    target = len({ffind(i) for i in range(nl)})
    pts = list(C); random.shuffle(pts); used = set(); T = []; num = nl
    for g in pts:
        if num == target: break
        u, v = find(line[g]), find(line[other(g)])
        if u == v: continue
        w = [fr(s, k) for s in arms(g) for k in range(Len)]
        assert len({line[s] for s in arms(g)}) == len(arms(g)), 'strands on one line'
        if any(y in used for y in w): continue
        used.update(w); T.append(g); comp[u] = v; num -= 1
    if num != target: return 'T not found'
    S = set(); succ = lambda g: fr(fx(g)) if g in S else fr(g)
    U = {line[one]}; cnt = [0, 0]
    while True:
        cross = [g for g in T if (line[g] in U) != (line[other(g)] in U)]
        if not cross: break
        g = random.choice(cross); p = arms(g)
        assert not any(fr(s, k) in S for s in p for k in range(Len)), 'window not free'
        old = [line[s] in U for s in p]
        first = next(i for i in range(len(p)) if old[i])
        start = {s: i for i, s in enumerate(p)}; seq = []; y = p[first]
        while True:                                       # the order of the strands on the old cycle
            if y in start: seq.append(start[y])
            y = succ(y)
            if y == p[first]: break
        assert sorted(seq) == [i for i in range(len(p)) if old[i]]
        o = octs(g); single = old[0] != old[2] or old[1] != old[3]
        if single: seq = [i for i in seq if i < 4]        # only the strands of the first octagon matter
        tau = list(range(len(p)))
        for i, j in zip(seq, seq[1:] + seq[:1]): tau[i] = j
        if single:
            j = next(j for j in (1, 2, 3) if through(lambda i: tau[(i + j) % 4] if i < 4 else i, 4))
            sw = [fr(s, e * k) for s in o for k in range(j)]; cnt[0] += 1; strands = o
        else:
            assert not caseA and old[0] != old[1]
            m, k2 = next(mn for mn in MASKS if through(lambda i: tau[four(mn[0], mn[1], i)], 7))
            q = octs(fr(fx(g)))
            sw = [fr(s, e * k) for s in o for k in range(4) if m >> k & 1] + \
                 [fr(s, e * k) for s in q for k in range(4) if k2 >> k & 1]; cnt[1] += 1; strands = p
        S.update(sw); U |= {line[s] for s in strands}
        k = 0; y = p[first]; y0 = y
        while True:
            y = succ(y); k += 1
            if y == y0: break
        assert k == n * len(U), 'the old cycle and the new lines are not one cycle'
    assert len(U) == nl, 'not everything reached'
    return f'|bc| in Q {e}, M {M}, rotations {len(C)}, lines {nl}, x normalizes E: {"yes" if caseA else "no"}, |T| {len(T)}, steps with one octagon {cnt[0]}, with two {cnt[1]}: one cycle'

if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    limit = float(sys.argv[2]) if len(sys.argv) > 2 else 50
    t0 = time.time(); num = 0; two = 0; kinds = [0, 0]; fail = 0
    G = list(groups()); random.seed(seed); random.shuffle(G)
    while time.time() - t0 < limit:
        for t in G:
            if time.time() - t0 > limit: break
            res = run(*t, M=random.choice([20, 30, 45, 60]))
            if res is None: continue
            if res == 'T not found': fail += 1; continue
            num += 1; two += ', with two 0' not in res; kinds['E: no' in res] += 1
            if num <= 12: print(res, flush=True)
    print(num, 'runs, all with one cycle;', two, 'with a two-octagon step; x normalizes E in', kinds[0], 'of them; T not found', fail, 'times')
