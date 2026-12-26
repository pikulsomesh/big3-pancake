"""Checks Theorem 1 of QUOTIENT_LIFTS.md on random examples.

M = F_2^n, K a random subspace, T a random invertible matrix of order m, K_i = T^i K.
Layer i is M/K_i (i mod m); v+K_i is joined to u+K_(i+1) when v+u+t_i lies in K_i+K_(i+1).
When the K_i span M, switching inside the complete bipartite blocks must give one cycle.
"""
import random

def reduce(v, basis):
    for b in basis:
        v = min(v, v ^ b)
    return v

def span(vs):
    basis = []
    for v in vs:
        v = reduce(v, basis)
        if v:
            basis = [min(b, b ^ v) for b in basis] + [v]
            basis.sort(reverse=True)
    return basis

def apply(T, v):
    r = 0
    for i, col in enumerate(T):
        if v >> i & 1:
            r ^= col
    return r

def example(n, dim, rng):
    while True:
        T = [rng.randrange(1, 1 << n) for _ in range(n)]
        if len(span(T)) < n:
            continue
        P, m = T, 1
        while P != [1 << i for i in range(n)] and m <= 40:
            P = [apply(T, c) for c in P]
            m += 1
        if not 2 <= m <= 40:
            continue
        K = [span([rng.randrange(1, 1 << n) for _ in range(dim)])]
        for _ in range(m - 1):
            K.append(span([apply(T, v) for v in K[-1]]))
        if len(K[0]) < n and len(span([v for k in K for v in k])) == n:
            return m, K

def run(n, dim, rng):
    m, K = example(n, dim, rng)
    t = [rng.randrange(1 << n) for _ in range(m)]
    succ, blocks = {}, []
    for i in range(m):
        j = (i + 1) % m
        J = span(K[i] + K[j])
        block = {}
        for v in range(1 << n):
            b = block.setdefault(reduce(v, J), (set(), set()))
            b[0].add((i, reduce(v, K[i])))
            b[1].add((j, reduce(v ^ t[i], K[j])))
        for tails, heads in block.values():
            assert len(tails) == len(heads)
            tails, heads = list(tails), list(heads)
            rng.shuffle(heads)
            succ.update(zip(tails, heads))
            blocks.append(tails)
    label = {}
    def walk(s, name):
        u = s
        while True:
            label[u] = name
            u = succ[u]
            if u == s:
                return
    k = 0
    for s in succ:
        if s not in label:
            walk(s, s)
            k += 1
    changed = True
    while changed:
        changed = False
        for b in blocks:
            for x in b[1:]:
                if label[x] != label[b[0]]:
                    succ[x], succ[b[0]] = succ[b[0]], succ[x]
                    walk(x, label[b[0]])
                    k -= 1
                    changed = True
    u, seen = next(iter(succ)), set()
    while u not in seen:
        seen.add(u)
        u = succ[u]
    assert k == 1 and len(seen) == len(succ), (n, dim, m, k)
    return m, len(succ)

rng = random.Random(1)
sizes = [run(n, d, rng) for n in range(2, 9) for d in range(1, n) for _ in range(20)]
print(len(sizes), "examples, one cycle every time; largest graph", max(s for _, s in sizes), "vertices")
