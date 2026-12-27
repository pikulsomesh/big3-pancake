#!/usr/bin/env python3
"""Finite steps of SIX_POINTS.md; reads the output of check_six_points.g."""
import random, sys
from math import gcd
p = 2**61 - 1

def rank(M):
    n, r = len(M), 0
    for c in range(n):
        q = next((i for i in range(r, n) if M[i][c]), None)
        if q is None:
            continue
        M[r], M[q] = M[q], M[r]
        inv = pow(M[r][c], -1, p)
        for i in range(r + 1, n):
            f = M[i][c] * inv % p
            if f:
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r

def forest(points, Z, triples):
    """Is there a tree of triples with at most one point in Z, Z merged?  Full rank proves it."""
    idx = {q: i for i, q in enumerate(sorted(set(points) - Z))}
    M = [[0] * len(idx) for _ in idx]
    for T in triples:
        if len(set(T)) < 3 or sum(q in Z for q in T) > 1:
            continue
        w = random.randrange(1, p)
        for k in range(3):
            i, j = idx.get(T[k]), idx.get(T[(k + 1) % 3])
            if i is not None and j is not None:
                M[i][j] = (M[i][j] + w) % p
                M[j][i] = (M[j][i] - w) % p
    return len(idx), rank(M)

def comps(n, edges):
    P = list(range(n))
    def f(x):
        while P[x] != x:
            P[x] = P[P[x]]; x = P[x]
        return x
    for x, y in edges:
        P[f(x)] = f(y)
    return [f(x) for x in range(n)]

def quotient(l):
    A, w, t = l.split('|')
    m, order, v, _ = map(int, A.split())
    Z, t = set(eval(w)), eval(t)
    if v == 1:
        return
    need, rk = forest(range(1, v + 1), Z, t)
    print(f'quotient |bc|={m} order {order} points {v} loop points {len(Z)}: rank {rk} of {need}')

def lift(l):
    A, t = l.split('|')
    A = eval(A); m, N, j = A
    g = [[x - 1 for x in r] for r in eval(t)]
    n = len(g[0]); G = dict(zip('abc', g))
    def go(x, w):
        for ch in w:
            x = G[ch][x]
        return x
    pt = comps(n, [(i, G[s][i]) for s in 'bc' for i in range(n)])
    edges = {frozenset((i, G[s][i])) for s in 'bc' for i in range(n)}
    loop, x, Z = set(), 0, set()
    while True:
        for ch in 'cabacacabaca':
            y = G[ch][x]; loop.add(frozenset((x, y))); Z.add(pt[x]); x = y
        if x == 0:
            break
    new = edges ^ loop
    cyc = comps(n, [tuple(e) for e in new])
    at = {cyc[i] for i in range(n) if pt[i] in Z}
    need, rk = forest(pt, Z, [(pt[x], pt[G['a'][x]], pt[go(x, 'ba')]) for x in range(n)])
    # hexagon at r and its translates through the same outside point
    r = go(0, 'bcbcb'); y = pt[go(r, 'ba')]
    pairs = set()
    for x in range(n):
        h = [go(x, 'ababab'[:k]) for k in range(6)]
        if y not in {pt[q] for q in h} or y in Z:
            continue
        e = [frozenset((h[k], h[(k + 1) % 6])) in new for k in range(6)]
        q = [cyc[i] for i in h if pt[i] in Z]
        if len(q) == 4 and e[0] != e[1] and e == e[:2] * 3 and len(set(q)) == 2:
            pairs.add(frozenset(q))
    ids = sorted(at); ix = {c: i for i, c in enumerate(ids)}
    joined = len(set(comps(len(ids), [tuple(ix[c] for c in e) for e in pairs]))) == 1
    ok = len(at) == gcd(N, 2 * j - 1) and joined and rk == need
    print(f'G with |bc| in Q = {m}, |z| = {N}, j = {j}, order {n}: cycles at the loop {len(at)}, '
          f'rank {rk} of {need}', 'ok' if ok else 'FAILS')

for line in open(sys.argv[1]).read().replace('\\\n', '').replace('\n', ' ').replace('LIFT', '\nLIFT').replace('CASE', '\nCASE').replace('#', '\n#').split('\n'):
    if line.startswith('CASE'):
        quotient(line[4:])
    elif line.startswith('LIFT'):
        lift(line[4:])
