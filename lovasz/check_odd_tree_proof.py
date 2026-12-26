"""Runs the proof of ODD_TREES.md as an algorithm.

A tree is odd if its number of matchings is odd, which is the same as det(I + A) = 1 over GF(2).
Starting from one vertex, an odd subtree T of G is enlarged by one of the moves of the proof
until it spans every vertex of degree at least 3. Every step is recomputed from scratch.
"""
import random
import sys

def matchings(adj, verts):
    """(number of matchings mod 2) of the forest induced by the tree edges adj on verts."""
    total, seen = 1, set()
    for s in verts:
        if s in seen:
            continue
        order, parent = [s], {s: None}
        for u in order:
            for w in adj[u]:
                if w in verts and w != parent[u]:
                    parent[w] = u
                    order.append(w)
        assert len(order) == len(set(order)), "not a forest"
        seen.update(order)
        h, h1 = {}, {}   # matchings of the branch at u, and of the branch without u
        for u in reversed(order):
            free, used = 1, 0
            for w in adj[u]:
                if w in verts and w != parent[u]:
                    free, used = free * h[w] % 2, (used * h[w] + free * h1[w]) % 2
            h1[u], h[u] = free, (free + used) % 2
        total = total * h[s] % 2
    return total

def path(adj, u, v):
    parent, queue = {u: None}, [u]
    for x in queue:
        for y in adj[x]:
            if y not in parent:
                parent[y] = x
                queue.append(y)
    p = [v]
    while p[-1] != u:
        p.append(parent[p[-1]])
    return p[::-1]

def edited(adj, add, remove):
    new = {u: set(s) for u, s in adj.items()}
    for u, v in add:
        new.setdefault(u, set()).add(v)
        new.setdefault(v, set()).add(u)
    for u, v in remove:
        new[u].discard(v)
        new[v].discard(u)
    return new

def odd(adj):
    return matchings(adj, set(adj)) == 1

def enlarge(G, T, w, moves):
    """w is outside T with a neighbour in T; returns an odd tree with more vertices."""
    inside = [v for v in G[w] if v in T]
    v = inside[0]
    for u in inside:
        if matchings(T, set(T) - {u}) == 0:
            moves["leaf"] += 1
            return edited(T, [(w, u)], [])
    for x in G[w]:
        if x not in T:
            moves["two new vertices"] += 1
            return edited(T, [(w, v), (w, x)], [])
    assert len(inside) >= 3
    v1, v2, v3 = random.sample(inside, 3)
    for x, y in ((v1, v2), (v1, v3), (v2, v3)):
        p = path(T, x, y)
        for e in zip(p, p[1:]):
            new = edited(T, [(w, x), (w, y)], [e])
            if odd(new):
                moves["one exchange"] += 1
                return new
        assert len(p) % 3 == 1
    ps = {(x, y): path(T, x, y) for x in (v1, v2, v3) for y in (v1, v2, v3) if x != y}
    centre = (set(ps[v1, v2]) & set(ps[v1, v3]) & set(ps[v2, v3])).pop()
    legs = sorted((v1, v2, v3), key=lambda x: -len(path(T, x, centre)))
    p, q = path(T, legs[0], centre), path(T, legs[1], centre)
    moves["two exchanges"] += 1
    return edited(T, [(w, v1), (w, v2), (w, v3)], [(p[0], p[1]), (q[1], q[2])])

def grow(G, moves):
    T = {next(iter(G)): set()}
    while True:
        border = [w for w in G if w not in T and any(v in T for v in G[w])
                  and (len(G[w]) >= 3)]
        if not border:
            return T
        size = len(T)
        T = enlarge(G, T, random.choice(border), moves)
        assert len(T) > size and odd(T)
        assert sum(map(len, T.values())) == 2 * (len(T) - 1) and all(v in G[u] for u in T for v in T[u])

def random_graph(n, extra):
    """Connected, minimum degree at least 3."""
    G = {u: set() for u in range(n)}
    def join(u, v):
        if u != v:
            G[u].add(v)
            G[v].add(u)
    kind = random.randrange(3)
    for u in range(1, n):
        join(u, u - 1 if kind else random.randrange(u))
    near = random.choice([4, 8, n])
    for u in range(n):
        while len(G[u]) < 3:
            join(u, (u + random.randint(-near, near)) % n)
    for _ in range(extra):
        join(random.randrange(n), random.randrange(n))
    return G

if __name__ == "__main__":
    random.seed(1)
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    moves = dict.fromkeys(("leaf", "two new vertices", "one exchange", "two exchanges"), 0)
    for _ in range(trials):
        n = random.randint(4, 40)
        G = random_graph(n, random.choice([0, 0, n // 4]))
        assert len(grow(G, moves)) == n
    # the case that needs two exchanges: a path with 3k + 1 vertices, w joined to three of them
    for a in range(3, 19, 3):
        for b in range(3, 19, 3):
            for c in range(0, 13, 3):
                n = a + b + c + 1
                T = {u: set() for u in range(n)}
                for start, leg in ((1, a), (a + 1, b), (a + b + 1, c)):
                    for i in range(leg):
                        u, v = start + i, start + i - 1 if i else 0
                        T[u].add(v)
                        T[v].add(u)
                ends = [a, a + b, a + b + c if c else 0]
                G = {u: set(s) for u, s in T.items()}
                G["w"] = set(ends)
                assert odd(T)
                new = enlarge(G, T, "w", moves)
                assert odd(new) and len(new) == n + 1
    print(trials, "random graphs, spanning odd tree every time; moves used:", moves)
