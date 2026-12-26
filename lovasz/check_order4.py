"""Finite checks for ORDER4.md. Run check_order4.g first (it writes order4_groups.txt), then: python3 check_order4.py

1. Section 6: every action of a group with (ab)^3 = (ac)^4 = 1 on a point graph of degree 3, 4 or 5 with an even number
   of points. Is there a forest of hexagons that joins all points once the points of the loop (ac)^4 are merged?
2. Section 5: the same for the groups of degree d = 6 in order4_groups.txt.
3. Section 6: Hamilton cycles in the groups of degree d = 4 in order4_groups.txt, walked step by step.
"""
import itertools
import random

HAMILTON = {  # (order, |bc|): (word, number of repetitions)
    (144, 12): ("abcbacabcbcbcbacabcbacbc", 6), (48, 4): ("abcabcacabcabcbc", 3),
    (576, 24): ("ababacabacacacababacacac", 24), (192, 8): ("acabacacbcabacac", 12),
    (288, 12): ("abacabacacababacabacacac", 12), (144, 6): ("ababacabcbac", 12), (96, 4): ("acacabacacbcabac", 6)}


def point_graphs():
    yield "K4", 4, set(itertools.combinations(range(4), 2))
    yield "K6", 6, set(itertools.combinations(range(6), 2))
    yield "octahedron", 6, {(i, j) for i, j in itertools.combinations(range(6), 2) if i // 2 != j // 2}
    cube = [(x, x ^ (1 << k)) for x in range(8) for k in range(3) if x < x ^ (1 << k)]
    yield "line graph of the cube", 12, {(i, j) for i, j in itertools.combinations(range(12), 2)
                                         if set(cube[i]) & set(cube[j])}
    phi = (1 + 5 ** .5) / 2
    pts = [p for s in (1, -1) for t in (phi, -phi) for p in ((0, s, t), (s, t, 0), (t, 0, s))]
    yield "icosahedron", 12, {(i, j) for i, j in itertools.combinations(range(12), 2)
                              if abs(sum((x - y) ** 2 for x, y in zip(pts[i], pts[j])) - 4) < 1e-6}


def automorphisms(n, edges):
    adj = [[(min(i, j), max(i, j)) in edges for j in range(n)] for i in range(n)]
    out = []

    def extend(p):
        k = len(p)
        if k == n:
            out.append(tuple(p))
            return
        for x in range(n):
            if x not in p and all(adj[x][p[i]] == adj[k][i] for i in range(k)):
                extend(p + [x])
    extend([])
    return out


def compose(g, h):  # the permutation x -> g(h(x))
    return tuple(g[x] for x in h)


def inverse(g):
    return tuple(sorted(range(len(g)), key=lambda i: g[i]))


def closure(gens, one, times):
    seen, todo = {one}, [one]
    while todo:
        g = todo.pop()
        for x in gens:
            h = times(g, x)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return seen


def forest(v, triples, loop):
    """A forest of (v - |loop|)/2 triples after merging the points of loop, by complete search. None if there is none."""
    free = [t for t in triples if len(set(t) & loop) < 2]
    need = (v - len(loop)) // 2

    def go(i, comp, chosen):
        if len(chosen) == need:
            return chosen
        for j in range(i, len(free) - (need - len(chosen)) + 1):
            r = {comp[p] for p in free[j]}
            if len(r) == 3:
                m = min(r)
                res = go(j + 1, [m if q in r else q for q in comp], chosen + [free[j]])
                if res is not None:
                    return res
        return None
    return go(0, [min(loop) if i in loop else i for i in range(v)], [])


def random_forest(v, triples, loop, tries=100000):
    free = [t for t in triples if len(set(t) & loop) < 2]
    rng = random.Random(1)
    for _ in range(tries):
        rng.shuffle(free)
        comp, count = [min(loop) if i in loop else i for i in range(v)], 0
        for t in free:
            r = {comp[p] for p in t}
            if len(r) == 3:
                comp, count = [min(r) if q in r else q for q in comp], count + 1
        if count == (v - len(loop)) // 2:
            assert len(set(comp)) == 1
            return True
    return False


def small_degrees():
    for name, n, edges in point_graphs():
        auts = automorphisms(n, edges)
        one = tuple(range(n))
        invs = [p for p in auts if compose(p, p) == one]
        seen, tally = set(), {}
        for a, b in itertools.product(invs, invs):
            ab = compose(a, b)
            if a == one or ab == one or compose(ab, compose(ab, ab)) != one:
                continue
            for c in invs:
                sq = compose(compose(a, c), compose(a, c))
                if compose(sq, sq) != one:
                    continue
                if len(auts) <= 200:  # one representative up to automorphisms
                    if (a, b, c) in seen:
                        continue
                    for g in auts:
                        seen.add(tuple(compose(compose(g, x), inverse(g)) for x in (a, b, c)))
                group = closure((a, b, c), one, compose)
                if len({g[0] for g in group}) < n:
                    continue
                stab = closure((b, c), one, compose)
                signed = closure(((a, 1), (b, 1), (c, 1)), (one, 0),
                                 lambda g, x: (compose(g[0], x[0]), g[1] ^ x[1]))
                signed_stab = closure(((b, 1), (c, 1)), (one, 0),
                                      lambda g, x: (compose(g[0], x[0]), g[1] ^ x[1]))
                for p in range(n):
                    if b[p] != p or c[p] != p or len(stab) * n != len(group):
                        continue
                    triples = {tuple(sorted({g[p], g[a[p]], g[b[a[p]]]})) for g in group}
                    if any(len(t) < 3 for t in triples):
                        continue
                    near = {(min(p, x), max(p, x)) for t in triples if p in t for x in t if x != p}
                    if near != {e for e in edges if p in e}:
                        continue
                    # G bipartite needs the stabiliser of p in the signed group to be generated by b and c
                    bip = len(signed_stab) * n == len(signed)
                    loop = {p, a[p], a[c[a[p]]], c[a[p]]}
                    ok = forest(n, sorted(triples), loop) is not None
                    key = (len(group), len(loop), "bipartite" if bip else "not bipartite", "forest" if ok else "NO forest")
                    tally[key] = tally.get(key, 0) + 1
        print(name)
        for key, count in sorted(tally.items()):
            print("   |G/N| = %d, %d points on the loop, %s: %s   (%d cases)" % (*key, count))


def read_groups():
    lines = open("order4_groups.txt").read().split("\n")
    for i in range(0, len(lines) - 3, 4):
        yield tuple(map(int, lines[i].split())), [[int(x) - 1 for x in l.split()] for l in lines[i + 1:i + 4]]


def order(p, q):  # order of the product of two generators, in a regular action
    x, k = q[p[0]], 1
    while x:
        x, k = q[p[x]], k + 1
    return k


def groups():
    for (d, size, m, k, v), (a, b, c) in read_groups():
        assert len(a) == size and order(a, b) == 3 and order(a, c) == 4 and order(b, c) == m
        point, count = [-1] * size, 0
        for x in range(size):
            if point[x] < 0:
                y = x
                while point[y] < 0:
                    point[y] = point[b[y]] = count
                    y = c[b[y]]
                count += 1
        assert count == v
        text = "d = %d, |G| = %d, |bc| = %d, |abac| = %d, v = %d: " % (d, size, m, k, v)
        if d == 6:
            loop, x = {point[0]}, 0
            for _ in range(4):
                x = a[x]
                loop.add(point[x])
                x = c[x]
            triples = sorted({tuple(sorted((point[x], point[a[x]], point[a[b[x]]]))) for x in range(size)})
            print(text + "loop with %d points, forest %s" % (len(loop), random_forest(v, triples, loop)))
        else:
            word, times = HAMILTON[size, m]
            x, seen = 0, set()
            for s in word * times:
                assert x not in seen
                seen.add(x)
                x = {"a": a, "b": b, "c": c}[s][x]
            assert x == 0 and len(seen) == size
            print(text + "Hamilton cycle (%s)^%d" % (word, times))


small_degrees()
groups()
