#!/usr/bin/env python3
"""Examples for THREE_ORDERS.md, section 7: D = <aba, c> and aDa have a reflection r in common, and also a group
K0 of k > 1 powers of abac.

The groups come from triples in PGL(2, p) with overlap {1, r} and |abac| = m, as in section 6.
  Subgroups of PGL(2, p) x D_q, where D_q is the dihedral group of order 2q and q is prime to m. The second
  components of a and b are the same reflection, and abac has order q there. Then k = q.
  Groups of 2 x 2 matrices of determinant 1 or -1 modulo p, for p = 3 modulo 4. Then K0 = {1, -1}.

All steps of section 7 are carried out:
  u = (r a)^2 generates a normal subgroup U of K0 of order e, and M = G/U;
  one copy of the curve is closed in M, and only its links are left out;
  the circles of the pattern in M lie over the circles of the pattern in G/K0;
  a tree of free hexagons gives one circle in M, and the diagonals are changed into a- or b-edges;
  the same choices in G. If e is a power of 2 this must give one circle again. Otherwise single hexagons
  are changed until one circle is left;
  the result is walked: every step is a generator and every element is visited exactly once.
The orders are far below the bounds of the theorem, so the tree and the last changes are found by a search.

usage: python3 check_three_lift.py       (about 20 seconds)
"""
import random
from math import gcd
from check_three_orders import ops, ONE, closure, order, triples
from check_three_refl import circles, one_circle, base, tree


def product(mul, q):
    """Pairs (x, (e, k)): x in PGL(2, p), and the map i -> e i + k modulo q."""
    def mult(g, h):
        (x, (e, k)), (y, (f, l)) = g, h
        return mul(x, y), (e * f, (e * l + k) % q)
    return mult, (ONE, (1, 0))


def matrices(p, a, b, c):
    """p = 3 mod 4: matrices of determinant -1 for a, b, c, with (ab)^3 = 1 and abac of even order."""
    def mult(x, y):
        return ((x[0] * y[0] + x[1] * y[2]) % p, (x[0] * y[1] + x[1] * y[3]) % p,
                (x[2] * y[0] + x[3] * y[2]) % p, (x[2] * y[1] + x[3] * y[3]) % p)

    def scale(x):
        d = (x[0] * x[3] - x[1] * x[2]) % p
        f = next(f for f in range(1, p) if (f * f * d + 1) % p == 0)
        return tuple(f * y % p for y in x)

    def minus(x):
        return tuple(-y % p for y in x)

    def power(x, k):
        y = ONE
        for _ in range(k):
            y = mult(y, x)
        return y
    a, b, c = scale(a), scale(b), scale(c)
    if power(mult(a, b), 3) != ONE:
        b = minus(b)
    s = mult(mult(mult(a, b), a), c)
    if next(k for k in range(1, 4 * p) if power(s, k) == ONE) % 2:
        c = minus(c)
    return a, b, c, mult


def elements(gens, one, mul):
    seen, todo = {one: 0}, [one]
    for x in todo:
        for s in gens:
            y = mul(x, s)
            if y not in seen:
                seen[y] = len(todo)
                todo.append(y)
    return seen, todo


def quotient(n, tables, left):
    """Orbits of the permutation `left`, and the tables on the orbits."""
    lab, k, rep = [-1] * n, 0, []
    for x in range(n):
        if lab[x] < 0:
            y = x
            while lab[y] < 0:
                lab[y] = k
                y = left[y]
            rep.append(x)
            k += 1
    for t in tables:
        assert all(lab[t[left[x]]] == lab[t[x]] for x in range(n)), 'normal subgroup'
    return lab, k, [[lab[t[x]] for x in rep] for t in tables]


def points(T, C):
    n = len(T)
    point, v = [-1] * n, 0
    for x in range(n):
        if point[x] < 0:
            y = x
            while point[y] < 0:
                point[y] = point[T[y]] = v
                y = C[T[y]]
            v += 1
    return point, v


def curve(tabs, turn):
    """From 1 along c, t, c, ..., c (turn letters c), then a, and the same once more."""
    A, B, T, C = tabs
    Q, ends, x = set(), set(), 0
    for _ in range(2):
        ends.add(x)
        for j in range(turn):
            Q.add(x)
            x = C[x]
            Q.add(x)
            if j < turn - 1:
                x = T[x]
        ends.add(x)
        x = A[x]
    assert x == 0, 'the copy is closed'
    assert len(Q) == 4 * turn and len(ends) == 4
    return Q, ends


def hexagons(A, B, Q):
    out, seen = [], [False] * len(A)
    for x in range(len(A)):
        if not seen[x]:
            h = [x]
            for s in (A, B, A, B, A):
                h.append(s[h[-1]])
            assert B[h[-1]] == x and len(set(h)) == 6
            for y in h:
                seen[y] = True
            if not any(y in Q for y in h):
                out.append(h)
    return out


def walk(tabs, Q, ends, hexes, state):
    """The edges of the cycle, and a walk along it."""
    A, B, T, C = tabs
    n = len(A)
    use = [set() for _ in range(n)]

    def add(x, y):
        use[x].add(y)
        use[y].add(x)
    for x in range(n):
        if x not in Q:
            add(x, C[x])
        else:
            add(x, A[x])
            add(x, B[x])
    for x in ends:                      # the edge opposite to two ends
        add(T[x], B[T[x]])
    for h, s in zip(hexes, state):
        for y in h:
            add(y, (A, B)[s][y])
    assert all(len(u) == 2 for u in use)
    prev, x, seen = None, 0, 0
    first = True
    while first or x != 0:
        first = False
        y = next(z for z in use[x] if z != prev)
        assert y in (A[x], B[x], C[x])
        prev, x = x, y
        seen += 1
    assert seen == n, 'Hamilton cycle'
    return n


def run(a, b, c, mul, one, m0, rng):
    at, G = elements([a, b, c], one, mul)
    n = len(G)
    t = mul(mul(a, b), a)
    tabs = [[at[mul(x, s)] for x in G] for s in (a, b, t, c)]
    # D, the powers of s = tc, the overlap
    s, pw, x = mul(t, c), [one], mul(t, c)
    while x != one:
        pw.append(x)
        x = mul(x, s)
    D = set(pw) | {mul(x, t) for x in pw}
    K = [x for x in D if mul(mul(a, x), a) in D]
    K0 = [x for x in pw if mul(mul(a, x), a) in D]
    k, m = len(K0), len(pw) // len(K0)
    assert m == m0 and len(K) == 2 * k and set(K0) == {pw[m * i] for i in range(k)}
    # the smaller turn: r = c (t c)^(turn - 1) in K, with 2 turn < m
    refl, turn, x = set(K) - set(K0), 1, c
    while x not in refl:
        x = mul(mul(x, t), c)
        turn += 1
    if 2 * turn > m:
        return None
    assert 2 * turn < m
    r, ra = x, mul(x, a)
    u = mul(ra, ra)
    assert u in K0
    U, x = [one], u
    while x != one:
        U.append(x)
        x = mul(x, u)
    # M = G/U and G/K0
    lab, size, tM = quotient(n, tabs, [at[mul(u, x)] for x in G])
    z = pw[m] if k > 1 else one
    labQ, sizeQ, tQ = quotient(n, tabs, [at[mul(z, x)] for x in G])
    assert size * len(U) == n and sizeQ * k == n
    down = [0] * size
    for x in range(n):
        down[lab[x]] = labQ[x]
    # the pattern in G/K0 and in M
    pt, v = points(tQ[2], tQ[3])
    QQ, eQ = curve(tQ, turn)
    linkQ = [-1 if x in QQ else tQ[3][x] for x in range(sizeQ)]
    labels, N = circles(base(tQ[0], tQ[1], tQ[2], QQ, eQ), linkQ)
    QM, eM = curve(tM, turn)
    link = [-1 if x in QM else tM[3][x] for x in range(size)]
    pair = base(tM[0], tM[1], tM[2], QM, eM)
    lM, NM = circles(pair, link)
    bagQ = [set() for _ in range(N)]
    for x in range(sizeQ):
        if labels[x] >= 0:
            bagQ[labels[x]].add(pt[x])
    bagM = [set() for _ in range(NM)]
    for x in range(size):
        if lM[x] >= 0:
            bagM[lM[x]].add(pt[down[x]])
    assert sorted(map(sorted, bagQ)) == sorted(map(sorted, bagM)), 'same circles'
    assert N == v - 1 - 2 * (turn - 1)
    bag = [0] * v
    for i, B in enumerate(bagM):
        for x in B:
            bag[x] = i
    # a tree of hexagons, one circle in M, and states a or b
    hexes = hexagons(tM[0], tM[1], QM)
    Tr = tree([tuple(bag[pt[down[y]]] for y in h[:3]) for h in hexes], N, rng)
    state = [None] * len(hexes)

    def put(i, s):
        state[i] = s
        for y in hexes[i]:
            pair[y] = tM[s][y]
    for i in Tr:
        put(i, 0)
    start, rest = next(x for x in range(size) if x not in QM), size - len(QM)
    assert one_circle(pair, link, start, rest), 'the tree gives one circle'
    for i in range(len(hexes)):
        if state[i] is None:
            put(i, 0)
            if not one_circle(pair, link, start, rest):
                put(i, 1)
                assert one_circle(pair, link, start, rest), 'a or b'
    walk(tM, QM, eM, hexes, state)
    # the same states in G
    of = {y: i for i, h in enumerate(hexes) for y in h}
    QG = {x for x in range(n) if lab[x] in QM}
    eG = {x for x in range(n) if lab[x] in eM}
    hG = hexagons(tabs[0], tabs[1], QG)
    sG = [state[of[lab[h[0]]]] for h in hG]
    pair = base(tabs[0], tabs[1], tabs[2], QG, eG)
    link = [-1 if x in QG else tabs[3][x] for x in range(n)]

    def putG(i, s):
        sG[i] = s
        for y in hG[i]:
            pair[y] = tabs[s][y]
    for i, s in enumerate(sG):
        putG(i, s)
    lG, cnt = circles(pair, link)
    lifted, changed = cnt, 0
    e = len(U)
    if e & (e - 1) == 0:
        assert cnt == 1, 'one circle over a power of 2'
    while cnt > 1:
        i = rng.randrange(len(hG))
        if len({lG[y] for y in hG[i]}) == 1 and rng.random() < .9:
            continue
        putG(i, 1 - sG[i])
        l2, c2 = circles(pair, link)
        if c2 <= cnt:
            lG, cnt = l2, c2
            changed += 1
        else:
            putG(i, 1 - sG[i])
    walk(tabs, QG, eG, hG, sG)
    return n, m, k, e, v, turn, N, lifted, changed


def report(text, out):
    print(text + ': order %d, m = %d, |K0| = %d, e = %d, %d points, turn %d, %d circles in M, %d in G, '
          '%d changes. Hamilton cycle walked' % out, flush=True)


def main():
    rng = random.Random(5)
    for p, want in ((7, {7: (2, 3, 5, 6)}), (11, {11: (2, 3, 4)}), (13, {7: (2, 3, 4, 8)}),
                    (17, {8: (3,), 9: (2,)}), (19, {9: (2,)})):
        for a, b, c, mul in triples(p, lambda x, y, z: z in want, rng):
            t = mul(mul(a, b), a)
            D = closure([t, c], mul)
            K = [x for x in D if x != ONE and mul(mul(a, x), a) in D]
            if len(K) != 1 or len(closure([a, b, c], mul)) != p * (p * p - 1):
                continue
            if order(K[0], mul) != 2 or order(mul(K[0], t), mul) <= 2:
                continue                # r has to be a reflection with (r t)^2 not 1
            m = len(D) // 2
            for q in want.pop(m):
                assert gcd(m, q) == 1
                mult, one = product(mul, q)
                A, B, C = (a, (-1, 0)), (b, (-1, 0)), (c, (-1, 1 % q))
                report('PGL(2, %d) and D_%d' % (p, q),
                       run(A, B, C, mult, one, m, rng) or run(B, A, C, mult, one, m, rng))
            if p % 4 == 3 and m % 2 == 1:
                A, B, C, mult = matrices(p, a, b, c)
                report('2 x 2 matrices of determinant 1 or -1 modulo %d' % p,
                       run(A, B, C, mult, ONE, m, rng) or run(B, A, C, mult, ONE, m, rng))
            if not want:
                break


if __name__ == '__main__':
    main()
