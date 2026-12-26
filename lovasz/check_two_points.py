#!/usr/bin/env python3
"""Checks TWO_POINTS.md on random bipartite groups with (ab)^3 = 1.

For closed walks a x1 a x2 ... a xr = 1 (xi in {b, c}, both letters used, r odd, r different points)
the points with letter b and those with letter c are contracted to one point each. The rank of a
random skew matrix over GF(p) decides whether a forest of triples joins everything. If it does, the
forest is extracted, its hexagons are switched and the resulting 2-factor is walked in full.

usage: check_two_points.py seconds seed [largest group order]"""
import random, sys, time

P = 2147483647
secs, seed = float(sys.argv[1]), int(sys.argv[2])
maxo = int(sys.argv[3]) if len(sys.argv) > 3 else 400
random.seed(seed)


def involution(n):
    p = list(range(n)); q = p[:]; random.shuffle(p)
    for i in range(random.randint(1, n // 2)):
        q[p[2 * i]], q[p[2 * i + 1]] = p[2 * i + 1], p[2 * i]
    return tuple(q)


def group(n):
    """Tables of right multiplication by a, b, c, or None."""
    g = [involution(n) for _ in range(3)]
    ab = tuple(g[1][x] for x in g[0])
    if ab == tuple(range(n)) or any(ab[ab[ab[x]]] != x for x in range(n)):
        return None
    ix, el, R = {tuple(range(n)): 0}, [tuple(range(n))], [[], [], []]
    for e in el:
        for s in range(3):
            w = tuple(g[s][x] for x in e)
            if w not in ix:
                ix[w] = len(el); el.append(w)
                if len(el) > maxo:
                    return None
            R[s].append(ix[w])
    col = [None] * len(el); col[0] = 0; todo = [0]
    for u in todo:
        for r in R:
            if col[r[u]] is None:
                col[r[u]] = 1 - col[u]; todo.append(r[u])
            elif col[r[u]] == col[u]:
                return None
    return R


def rank(rows, n):
    rows = [r[:] for r in rows]; rk = 0
    for c in range(n):
        p = next((i for i in range(rk, n) if rows[i][c]), None)
        if p is None:
            continue
        rows[rk], rows[p] = rows[p], rows[rk]
        inv = pow(rows[rk][c], P - 2, P)
        for i in range(rk + 1, n):
            if rows[i][c]:
                f = rows[i][c] * inv % P
                rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def spans(triples, n):
    A = [[0] * n for _ in range(n)]
    for t in triples:
        r = random.randrange(1, P)
        for i in range(3):
            x, y = t[i], t[(i + 1) % 3]
            A[x][y] = (A[x][y] + r) % P; A[y][x] = (A[y][x] - r) % P
    return rank(A, n) == n - 1


def walks(R, pt, v, rmax):
    """Shortest odd closed mixed walks with different points, as letter lists (1 = b, 2 = c)."""
    out = []
    def go(g, seen, w):
        if len(out) >= 6 or budget[0] <= 0:
            return
        budget[0] -= 1
        for x in random.sample((1, 2), 2):
            h = R[x][R[0][g]]
            if h == 0:
                if len(w) + 1 == target and len(set(w + [x])) == 2:
                    out.append(w + [x])
            elif len(w) + 1 < target and pt[h] not in seen:
                go(h, seen | {pt[h]}, w + [x])
    for target in range(3, rmax + 1, 2):
        budget = [20000]
        go(0, {pt[0]}, [])
        if out:
            break
    return out


stats = {"groups": 0, "loops": 0, "forest": 0, "walked": 0, "bad": 0}
seen, t0 = set(), time.time()
while time.time() - t0 < secs:
    R = group(random.randint(5, 10))
    if not R or len(R[0]) < 24:
        continue
    N, (a, b, c) = len(R[0]), R
    pt = [-1] * N; v = 0
    for g in range(N):
        if pt[g] < 0:
            u = g
            while pt[u] < 0:
                pt[u] = v; w = b[u]; pt[w] = v; u = c[w]
            v += 1
    hexes = []; done = [False] * N
    for g in range(N):
        if not done[g]:
            h = [g, b[g], a[b[g]], b[a[b[g]]], a[g], b[a[g]]]
            for u in h: done[u] = True
            hexes.append(h)
    key = (N, v)
    if v % 2 or a[0] in [g for g in range(N) if pt[g] == pt[0]] or (key in seen and random.random() < .7):
        continue
    found = walks(R, pt, v, 13)
    if not found:
        continue
    stats["groups"] += key not in seen; seen.add(key)
    for w in found:
        stats["loops"] += 1
        left = [0] * N                         # the colour left out at each vertex
        name = {}; g = 0
        for x in w:                            # the edge {ga, gax} is left out
            u = a[g]; g = R[x][u]
            left[u] = left[g] = x; name[pt[g]] = v + x
        ids = {}
        def cl(p):
            return ids.setdefault(name.get(p, p), len(ids))
        for p in range(v): cl(p)
        n = len(ids)
        assert n % 2 == 1
        use = [h for h in hexes if all(left[u] == 0 for u in h)]
        tr = [[cl(pt[h[0]]), cl(pt[h[2]]), cl(pt[h[4]])] for h in use]
        keep = [i for i in range(len(use)) if len(set(tr[i])) == 3]
        if not spans([tr[i] for i in keep], n):
            continue
        stats["forest"] += 1
        if n > 60:
            continue
        random.shuffle(keep)
        for i in keep[:]:
            rest = [j for j in keep if j != i]
            if 2 * len(rest) >= n - 1 and spans([tr[j] for j in rest], n):
                keep = rest
        assert 2 * len(keep) == n - 1
        for i in keep:
            for u in use[i]: left[u] = 1
        u, come, steps = 0, None, 0
        while True:
            s = next(s for s in range(3) if s != left[u] and s != come)
            u = R[s][u]; come = s; steps += 1
            if u == 0:
                break
        stats["walked"] += 1
        stats["bad"] += steps != N
print(stats)
sys.exit(stats["bad"] > 0)
