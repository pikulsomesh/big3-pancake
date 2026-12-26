"""Checks for KLEIN.md. Usage: python3 check_klein.py [seed] [seconds]

Random involutions a, b, c in S_5..S_9 with <a,b> and <b,c> sharing the four-group {1,b,z,bz}.
1. forests of octagons (or 2k-gons): number of cycles = components + corank(I + Deg + Adj) mod 2
2. |ab| = 4: find a Hamilton path of the line graph, build the tree of the theorem, walk the cycle.
"""
import random, sys, time
from collections import Counter

def mul(p, q): return tuple(q[i] for i in p)          # first p, then q
def power(p, n):
    r = tuple(range(len(p)))
    for _ in range(n): r = mul(r, p)
    return r
def order(p):
    e, k, x = tuple(range(len(p))), 1, p
    while x != e: x = mul(x, p); k += 1
    return k
def random_involution(n, rng):
    p, pts = list(range(n)), list(range(n)); rng.shuffle(pts)
    for i in range(rng.randint(1, n // 2)):
        x, y = pts[2 * i], pts[2 * i + 1]; p[x], p[y] = y, x
    return tuple(p)
def cayley(gens, cap):
    e = tuple(range(len(gens[0]))); index, elems, right, i = {e: 0}, [e], [[] for _ in gens], 0
    while i < len(elems):
        for j, s in enumerate(gens):
            y = mul(elems[i], s)
            if y not in index:
                if len(elems) >= cap: return None
                index[y] = len(elems); elems.append(y)
            right[j].append(index[y])
        i += 1
    return right
def cosets(right, js, N):
    comp, k = [-1] * N, 0
    for s in range(N):
        if comp[s] < 0:
            stack = [s]; comp[s] = k
            while stack:
                x = stack.pop()
                for j in js:
                    y = right[j][x]
                    if comp[y] < 0: comp[y] = k; stack.append(y)
            k += 1
    return comp, k
def cycles(right, block, switched, N):
    a, b, c = right; seen = bytearray(N); count = 0
    for s in range(N):
        if not seen[s]:
            count += 1; x = s
            while not seen[x]:
                seen[x] = 1; x = a[x] if block[x] in switched else b[x]
                seen[x] = 1; x = c[x]
    return count
def corank(rows):
    piv = {}
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(rows) - len(piv)
def hamilton_path(adj, rng, tries=60):
    """Posa rotations."""
    n = len(adj)
    for _ in range(tries):
        path = [rng.randrange(n)]; inside = set(path)
        for _ in range(200 * n):
            if len(path) == n: return path
            new = [y for y in adj[path[-1]] if y not in inside]
            if new:
                y = min(new, key=lambda y: (sum(t not in inside for t in adj[y]), rng.random()))
                path.append(y); inside.add(y)
            else:
                i = path.index(rng.choice(list(adj[path[-1]])))
                path[i + 1:] = reversed(path[i + 1:])
                if rng.random() < .1: path.reverse()
    return None

def main(seed, seconds):
    rng = random.Random(seed); start = time.time(); seen = set(); stat = Counter(); largest = 0
    while time.time() - start < seconds:
        n = rng.randint(5, 9); b, c = random_involution(n, rng), random_involution(n, rng)
        m = order(mul(b, c))
        if m % 2 or m < 4: continue
        z = power(mul(b, c), m // 2); z1 = mul(b, z)
        if z == b: continue
        a = None
        for _ in range(400):
            x = random_involution(n, rng); k = order(mul(x, b))
            if k % 2 == 0 and k >= 4 and power(mul(x, b), k // 2) == z1: a = x; break
        if a is None: continue
        right = cayley([a, b, c], 5100)
        if right is None or (len(right[0]), k, m) in seen: continue
        N = len(right[0]); seen.add((N, k, m))
        line, v = cosets(right, [1, 2], N); block, nb = cosets(right, [0, 1], N)
        on = [set() for _ in range(nb)]
        for x in range(N): on[block[x]].add(line[x])
        if v < 2 or any(len(s) != k // 2 for s in on): continue
        for _ in range(5):                                   # random forests
            p = list(range(v))
            def f(x):
                while p[x] != x: x = p[x]
                return x
            todo = list(range(nb)); rng.shuffle(todo); T = []
            for h in todo:
                q = [f(x) for x in on[h]]
                if len(set(q)) == len(q) and rng.random() < .8:
                    T.append(h)
                    for y in q[1:]: p[f(y)] = f(q[0])
            M = [1 << i for i in range(v + len(T))]
            for i, h in enumerate(T):
                for x in on[h]:
                    M[x] ^= (1 << x) | (1 << (v + i)); M[v + i] ^= (1 << (v + i)) | (1 << x)
            assert cycles(right, block, set(T), N) == len({f(x) for x in range(v)}) + corank(M)
        stat['formula, groups'] += 1
        if k != 4: continue
        adj = [set() for _ in range(v)]; name = {}
        for h, s in enumerate(on):
            x, y = s; adj[x].add(y); adj[y].add(x); name[x, y] = name[y, x] = h
        deg = min(map(len, adj))
        if v % 3 == 2 and deg < 3: stat['theorem does not apply'] += 1; continue
        path = hamilton_path(adj, rng)
        if path is None: stat['no Hamilton path of the line graph found'] += 1; continue
        E = [(path[i], path[i + 1]) for i in range(v - 1)]
        if v % 3 == 2:
            j = next(j for j in range(v) if j not in (1, 3) and path[j] in adj[path[2]])
            E[0 if j == 0 else 3] = (path[2], path[j]); stat['with an exchanged edge'] += 1
        assert cycles(right, block, {name[e] for e in E}, N) == 1
        stat['Hamilton cycle walked'] += 1; largest = max(largest, N)
    print(seed, dict(stat), 'largest order', largest)
main(int(sys.argv[1]) if len(sys.argv) > 1 else 1, float(sys.argv[2]) if len(sys.argv) > 2 else 40)
