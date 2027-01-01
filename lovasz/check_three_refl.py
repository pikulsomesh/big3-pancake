#!/usr/bin/env python3
"""Examples for THREE_ORDERS.md, section 6: <aba, c> and its conjugate by a have exactly {1, r} in common,
r a reflection, and |abac| is odd.

The groups are PGL(2, p), and a, b, c are involutions outside PSL(2, p) with (ab)^3 = 1.

1. Groups of order 12,144 and 24,360. All steps of section 6 are carried out: the closed curve through two
   points, the circles of both graphs, a tree of free hexagons, and the change of all diagonals into a- or
   b-edges. The result is walked: every step is a generator and every element is visited exactly once.
   |abac| is far below the bound of the theorem here, so the tree is found by a random search.
2. PGL(2, 811) and PGL(2, 18131) with |abac| = p: only the hypotheses of the theorem are checked.

usage: python3 check_three_refl.py       (about a minute)
"""
import random
from check_three_orders import ops, ONE, closure, triples


def overlap(a, t, c, mul):
    D = closure([t, c], mul)
    return len(D) // 2, [x for x in D if x != ONE and mul(mul(a, x), a) in D]


def circles(pair, link):
    """The circles of a pairing and the links. Vertices without a link get no label."""
    n = len(pair)
    lab = [-1] * n
    k = 0
    for x in range(n):
        if lab[x] < 0 and link[x] >= 0:
            y = x
            while lab[y] < 0:
                lab[y] = k
                y = link[y]
                lab[y] = k
                y = pair[y]
            k += 1
    return lab, k


def one_circle(pair, link, x, size):
    k, y = 0, x
    while True:
        y = pair[link[y]]
        k += 2
        if y == x:
            return k == size


def base(al, be, o, Q, ends):
    """Lean: ThreeRefl.base. Left-out links at Q; `ends` are joined by an edge of al."""
    out = [0] * len(al)
    for x in range(len(al)):
        if x in Q:
            out[x] = al[x] if x in ends else o[x]
        elif al[x] in Q:
            out[x] = be[al[x]]
        elif be[x] in Q and be[x] not in ends:
            out[x] = al[be[x]]
        elif o[x] in ends:
            out[x] = be[x]
        else:
            out[x] = o[x]
    return out


def base_points(A, T, Q, ends):
    """The same curve for the letters a, t, c (LARGE_DEGREE.md, section 10): off the curve the t-edges are
    used, so that the circles are points, except at the hexagons on the curve."""
    out = [0] * len(A)
    for x in range(len(A)):
        if A[x] in Q:
            out[x] = A[T[A[x]]]
        elif T[x] in ends:
            out[x] = T[A[T[x]]]
        elif A[T[x]] in Q:
            out[x] = A[x]
        else:
            out[x] = T[x]
    return out


def tree(trip, N, rng):
    """(N - 1)/2 triples that join N things: greedy, with random removals when stuck."""
    out = []
    while True:
        up = list(range(N))

        def find(i):
            while up[i] != i:
                up[i] = up[up[i]]
                i = up[i]
            return i
        for t in out:
            i, j, l = map(find, trip[t])
            up[i] = up[j] = l
        for t in rng.sample(range(len(trip)), len(trip)):
            i, j, l = map(find, trip[t])
            if i != j and j != l and i != l:
                up[i] = up[j] = l
                out.append(t)
        if 2 * len(out) == N - 1:
            return out
        rng.shuffle(out)
        del out[:rng.randrange(1, 8)]


def cycle(a, b, c, mul, r, m, rng):
    """Returns None if the other turn is the smaller one; then a and b have to be exchanged."""
    G = list(closure([a, b, c], mul))
    at = {x: i for i, x in enumerate(G)}
    n = len(G)
    t = mul(mul(a, b), a)
    A, B, T, C = ([at[mul(x, s)] for x in G] for s in (a, b, t, c))
    assert mul(a, r) == mul(r, a)
    turn, x = 1, c                      # r = c (t c)^(turn - 1)
    while x != r:
        x = mul(mul(x, t), c)
        turn += 1
    if 2 * turn > m:
        return None
    point = [-1] * n
    v = 0
    for x in range(n):
        if point[x] < 0:
            y = x
            while point[y] < 0:
                point[y] = point[T[y]] = v
                y = C[T[y]]
            v += 1
    # the curve: from 1 along c, t, c, ..., c to r, then a, and the same way back
    Q, ends = set(), set()
    x = at[ONE]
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
    assert x == at[ONE] and len(Q) == 4 * turn
    link = [-1 if y in Q else C[y] for y in range(n)]
    # the graph for a, b, c, where the diagonals are the t-edges, and the graph for a, t, c
    pair = base(A, B, T, Q, ends)
    lab, N = circles(pair, link)
    lab2, N2 = circles(base_points(A, T, Q, ends), link)

    def bags(lab, k):
        s = [set() for _ in range(k)]
        for x in range(n):
            if lab[x] >= 0:
                s[lab[x]].add(point[x])
        return sorted(map(sorted, s))
    b1, b2 = bags(lab, N), bags(lab2, N2)
    assert b1 == b2 and N == N2 and N % 2 == 1
    assert sorted(x for s in b1 for x in s) == list(range(v)), 'every point in exactly one bag'
    bag = [0] * v
    for i, s in enumerate(b1):
        for x in s:
            bag[x] = i
    # free hexagons, as six vertices in cyclic order
    hexes, seen = [], [False] * n
    for x in range(n):
        if not seen[x]:
            h = [x]
            for s in (A, B, A, B, A):
                h.append(s[h[-1]])
            for y in h:
                seen[y] = True
            if not any(y in Q for y in h):
                hexes.append(h)
    trip = [tuple(bag[point[y]] for y in h[:3]) for h in hexes]
    S = tree(trip, N, rng)

    def put(h, s):
        for y in h:
            pair[y] = s[y]
    size = n - len(Q)
    for i in S:
        put(hexes[i], A)
    start = next(x for x in range(n) if x not in Q)
    assert one_circle(pair, link, start, size), 'the tree gives one circle'
    inS = set(S)
    for i, h in enumerate(hexes):
        if i not in inS:
            put(h, A)
            if not one_circle(pair, link, start, size):
                put(h, B)
                assert one_circle(pair, link, start, size), 'a or b'
    # the edges of the cycle in X: links, matchings, and the fixed edges at the curve
    use = [[] for _ in range(n)]

    def add(x, y):
        use[x].append(y)
        use[y].append(x)
    for x in range(n):
        if link[x] > x:
            add(x, link[x])
    for h in hexes:
        s = A if pair[h[0]] == A[h[0]] else B
        for y in h:
            if s[y] > y:
                add(y, s[y])
    for x in Q:
        if x in ends:
            if A[x] > x:
                add(x, A[x])
            add(x, B[x])
        else:
            add(x, A[x])
            add(x, B[x])
    for x in ends:                      # the edge opposite to the two ends
        y = T[x]
        if B[y] > y:
            add(y, B[y])
    assert all(len(u) == 2 for u in use)
    walk, prev, x = [0], None, 0
    while True:
        y = use[x][0] if use[x][0] != prev else use[x][1]
        if y == 0:
            break
        walk.append(y)
        prev, x = x, y
    assert len(walk) == n == len(set(walk))
    assert all(walk[(i + 1) % n] in (A[x], B[x], C[x]) for i, x in enumerate(walk))
    return n, v, turn, N, len(S)


def large(p, rng):
    """t: x -> -x and c: x -> 1 - x fix the point at infinity, and tc has order p. Look for an involution a
    that commutes with a reflection r: x -> s - x of <t, c>, moves infinity, and has |at| = 3. With b = ata
    the group is PGL(2, p) if p = 3 mod 4: it contains an element of order p, it has no common fixed point,
    and t is not in PSL(2, p)."""
    norm, mul = ops(p)
    t, c = norm((-1 % p, 0, 0, 1)), norm((-1 % p, 1, 0, 1))
    while True:
        s, h = rng.randrange(1, p), rng.randrange(1, p)
        q = s * pow(2, -1, p) % p       # r fixes q and infinity; a exchanges them: a(x) = q + h / (x - q)
        a = norm((q, (h - q * q) % p, 1, -q % p))
        u = mul(a, t)
        if mul(mul(u, u), u) == ONE and u != ONE:
            break
    b = mul(mul(a, t), a)
    m, k = overlap(a, t, c, mul)
    w = mul(a, b)
    assert mul(mul(w, w), w) == ONE and mul(mul(a, b), a) == t
    assert m == p and k == [norm((-1 % p, s, 0, 1))] and mul(a, a) == mul(b, b) == mul(c, c) == ONE
    return m


def main():
    rng = random.Random(3)
    for p, want in ((23, 3), (29, 1)):
        for a, b, c, mul in triples(p, lambda x, y, z: z % 2 == 1 and z >= 7, rng):
            m, k = overlap(a, mul(mul(a, b), a), c, mul)
            if len(k) != 1 or mul(k[0], k[0]) != ONE:
                continue
            if len(closure([a, b, c], mul)) != p * (p * p - 1):
                continue
            out = cycle(a, b, c, mul, k[0], m, rng)
            if out is None:
                out = cycle(b, a, c, mul, mul(mul(mul(a, b), k[0]), mul(b, a)), m, rng)
            print('PGL(2,%d): |abac| = %d. Order %d, %d points, turn %d, %d circles, tree of %d hexagons, '
                  'Hamilton cycle walked' % ((p, m) + out), flush=True)
            want -= 1
            if not want:
                break
    for p in (811, 18131):
        assert p % 4 == 3 and all(p % q for q in range(2, int(p ** .5) + 1))
        print('PGL(2,%d): |abac| = %d, overlap {1, r}. Hypotheses hold' % (p, large(p, rng)))


if __name__ == '__main__':
    main()
