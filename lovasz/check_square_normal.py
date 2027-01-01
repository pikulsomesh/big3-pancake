"""Checks for SQUARE_NORMAL.md on lists of groups written by square_normal/groups.g.

python3 check_square_normal.py groups_4_1.txt groups_3_1.txt ... torus:3:3 torus:5:4

torus:m:k is the group (Z_m^2 x Z_k) : D_8 of section 7 of the page, which has m^2 lines and |ab| = 2k.

Theorem 1 (|ab| a power of 2): random spanning trees of the lines, switched, must give one cycle.
Theorem 2 (c commutes with (ab)^2, bipartite, at least two lines): the number of cycles must be one whenever
delta = (+ cycles) - (- cycles) of the tree is 1 or 2. The program also compares it with gcd(delta, |ab| / 2).
With one line: two switched ab-cycles of the same sign, at distance 2 on the line.
"""
import random
import sys
from math import gcd

random.seed(1)


def orbits(n, gens):
    label, k = [-1] * n, 0
    for x in range(n):
        if label[x] < 0:
            label[x], stack = k, [x]
            while stack:
                y = stack.pop()
                for g in gens:
                    if label[g[y]] < 0:
                        label[g[y]] = k
                        stack.append(g[y])
            k += 1
    return label, k


def signs(n, gens, values):
    """The homomorphism to {1, -1} with these values, or None."""
    s, stack = [0] * n, [0]
    s[0] = 1
    while stack:
        x = stack.pop()
        for g, v in zip(gens, values):
            if s[g[x]] == 0:
                s[g[x]] = v * s[x]
                stack.append(g[x])
            elif s[g[x]] != v * s[x]:
                return None
    return s


def order(p, q):
    x, k = 0, 0
    while True:
        x, k = q[p[x]], k + 1
        if x == 0:
            return k


def power_in_e(a, b, c, j):
    """Is (bc)^j in <b, (ab)^2>?"""
    x = y = 0
    for _ in range(j):
        x = c[b[x]]
    while x not in (y, b[y]):
        y = b[a[b[a[y]]]]
        if y == 0:
            return False
    return True


def cycles(n, a, b, c, face, on):
    seen, k = [False] * n, 0
    for x in range(n):
        if not seen[x]:
            k, y = k + 1, x
            while True:
                seen[y] = True
                y = (a if on[face[y]] else b)[y]
                seen[y] = True
                y = c[y]
                if y == x:
                    break
    return k


def tree(lines, ends, faces):
    parent, chosen = list(range(lines)), []

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for e in faces:
        p, q = map(root, ends[e])
        if p != q:
            parent[p] = q
            chosen.append(e)
    return chosen


def torus(m, k):
    """a = (1, 0; 1) * (-1) * B, b = B = diag(1, -1), c = swap. B inverts Z_k, c centralizes it."""
    one = (0, 0, 0, (1, 0, 0, 1), 1)

    def mul(g, h):
        (x, y, z, (p, q, r, s), e), (u, v, w, (i, j, l, o), f) = g, h
        return ((x + p * u + q * v) % m, (y + r * u + s * v) % m, (z + e * w) % k,
                (p * i + q * l, p * j + q * o, r * i + s * l, r * j + s * o), e * f)

    gens = [(1, 0, 1, (-1, 0, 0, 1), -1), (0, 0, 0, (1, 0, 0, -1), -1), (0, 0, 0, (0, 1, 1, 0), 1)]
    number, elements = {one: 0}, [one]
    for g in elements:
        for s in gens:
            h = mul(g, s)
            if h not in number:
                number[h] = len(elements)
                elements.append(h)
    return " ".join(str(x) for x in [len(elements)] + [number[mul(g, s)] + 1 for s in gens for g in elements])


def rows(name):
    return [torus(*map(int, name.split(":")[1:]))] if name.startswith("torus:") else open(name)


def check(name, stats):
    for row in rows(name):
        v = [int(x) for x in row.split()]
        n = v[0]
        a, b, c = ([x - 1 for x in v[1 + i * n:1 + (i + 1) * n]] for i in range(3))
        k = order(a, b) // 2
        left = [-1] * n                       # left multiplication by t = (ab)^2
        left[0] = b[a[b[a[0]]]]
        stack = [0]
        while stack:
            x = stack.pop()
            for g in (a, b, c):
                if left[g[x]] < 0:
                    left[g[x]] = g[left[x]]
                    stack.append(g[x])
        face, faces = orbits(n, [a, b])
        line, lines = orbits(n, [b, c, left])
        ends = [None] * faces
        for x in range(n):
            ends[face[x]] = (line[x], line[a[x]])

        def count(chosen):
            on = [False] * faces
            for e in chosen:
                on[e] = True
            return cycles(n, a, b, c, face, on)

        if faces == 1:                        # c in <a, b>: the ab-cycle is a Hamilton cycle
            stats["one ab-cycle only"] += 1
            continue
        if k & (k - 1) == 0:
            stats["theorem 1, groups"] += 1
            for _ in range(5):
                if count(tree(lines, ends, random.sample(range(faces), faces))) != 1:
                    stats["theorem 1, FAILURES"] += 1
        sigma = signs(n, (a, b, c), (-1, -1, -1))
        commutes = c[left[0]] == b[a[b[a[c[0]]]]]
        if sigma is None or not commutes:
            continue
        eps = signs(n, (a, b, c), (-1, -1, 1))
        if eps is None:
            assert k <= 2
            continue
        sign = [0] * faces
        for x in range(n):
            assert sign[face[x]] in (0, sigma[x] * eps[x])
            sign[face[x]] = sigma[x] * eps[x]
        if lines == 1:
            x = c[b[c[b[0]]]]
            good = count([face[0], face[x]]) == 1
            s = next(j for j in range(1, n) if power_in_e(a, b, c, j))
            key = "theorem 2, one line, s >= 8: " if s >= 8 else "theorem 2, one line, s < 8 (other proof): "
            stats[key + ("one cycle" if good else "several cycles")] += 1
            continue
        stats["theorem 2, groups with %s number of lines" % ("odd" if lines % 2 else "even")] += 1
        best = 0
        for _ in range(40):
            plus = random.choice((-1, 0, 1))
            faces_list = sorted(range(faces), key=lambda e: (plus * sign[e] * random.randint(0, 1), random.random()))
            chosen = tree(lines, ends, faces_list)
            delta, z = sum(sign[e] for e in chosen), count(chosen)
            if lines % 2 == 0 and z != gcd(delta, k):
                stats["theorem 2, count is not gcd(delta, k)"] += 1
            if abs(delta) in (1, 2):
                best += 1
                if z != 1:
                    stats["theorem 2, FAILURES"] += 1
        if best == 0:
            stats["theorem 2, no tree with delta 1 or 2 among 40 random ones"] += 1


if __name__ == "__main__":
    from collections import Counter
    total = Counter()
    for name in sys.argv[1:]:
        stats = Counter()
        check(name, stats)
        print(name, dict(stats))
        total += stats
    print("total", dict(total))
