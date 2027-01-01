#!/usr/bin/env python3
"""Examples for THIRD_ODD.md: D = <aba, c> and aDa have a reflection in common and a group K0 of powers of abac, and
m = |abac| / |K0| is odd and small.

1. m = 3, 5, 7, 9 and 11 with |K0| from 1 to 9: subgroups of B x D_q, where D_q is the dihedral group of order 2q. B is
   the symmetric group of degree 4 (m = 3), the symmetry group of the icosahedron (m = 5), or PGL(2, p).
   For m = 9 also the turn 3, which is not prime to m.
   All steps are carried out as in check_three_lift.py, and the Hamilton cycle is walked: every step is a generator and
   every element is visited exactly once. The tree and the choices in G are found by a random search.
2. m = 5 and the turn 2: the hexagon in reserve of section 3, on the third point of the first hexagon.
3. The list of the numbers m and k that are left, from the conditions of the theorem.

usage: python3 check_third_odd.py       (about 20 seconds)
"""
import random
from itertools import permutations
from math import gcd
from check_three_orders import triples, ONE
from check_three_lift import run, product, report, points, elements


def pmul(x, y):
    return tuple(y[i] for i in x)


def icosahedral(turn):
    """a, b, c in A5 x C2, as permutations of 5 + 2 points, with (ab)^3 = 1 and |abac| = 5."""
    one = tuple(range(7))

    def order(x):
        k, y = 1, x
        while y != one:
            k, y = k + 1, pmul(y, x)
        return k
    inv = [x + (6, 5) for x in permutations(range(5))
           if order(x + (5, 6)) == 2 and sum(x[i] != i for i in range(5)) == 4]
    a = inv[0]
    for b in inv:
        t = pmul(pmul(a, b), a)
        for c in inv:
            if order(pmul(a, b)) == 3 and order(pmul(t, c)) == 5:
                r = c
                for _ in range(turn - 1):
                    r = pmul(pmul(r, t), c)
                if pmul(a, r) == pmul(r, a):
                    return a, b, c, one


def with_dihedral(a, b, c, mul, one, m, q, rng):
    mult, _ = product(mul, q)
    A, B, C = (a, (-1, 0)), (b, (-1, 0)), (c, (-1, 1 % q))
    o = (one, (1, 0))
    return run(A, B, C, mult, o, m, rng) or run(B, A, C, mult, o, m, rng)


def reserve():
    """Section 3: the two other points of the hexagon in reserve are in no band and next to neither P0 nor P1."""
    a, b, c, one = icosahedral(2)
    at, G = elements([a, b, c], one, pmul)
    t = pmul(pmul(a, b), a)
    assert len(G) == 120
    tab = [[at[pmul(x, s)] for x in G] for s in (a, b, t, c)]
    pt, v = points(tab[2], tab[3])
    assert v == 12
    nb = [set() for _ in range(v)]
    for x in range(120):
        nb[pt[x]].add(pt[tab[0][x]])
    assert all(len(s) == 5 for s in nb)

    def go(word):
        x = 0
        for s in word:
            x = tab['abtc'.index(s)][x]
        return x
    r = 'ctc'
    P0, P1 = pt[0], pt[go('a')]
    first = 't' + r
    X = first + 'ta'
    res = X + 't' + r + 't' + r
    z, w = pt[go(res + 'a')], pt[go(res + 'ta')]
    assert pt[go(first)] == P0 and pt[go(res)] == pt[go(X)]
    for q in (z, w):
        assert q not in nb[P0] | nb[P1] | {P0, P1}
    assert z != w and pt[go(first + 'a')] in nb[P0] & nb[P1]
    print('m = 5, turn 2: 12 points, the hexagon in reserve has two points off the neighbours of both points of the curve')


def linear(p, m, turns, rng):
    """Generators of PGL(2, p) with |abac| = m and D n aDa = {1, r}, where the turn of r is one of the given ones."""
    for a, b, c, mul in triples(p, lambda x, y, z: z == m, rng):
        t = mul(mul(a, b), a)
        D, x = [ONE], mul(t, c)
        while x != ONE:
            D.append(x)
            x = mul(x, mul(t, c))
        D += [mul(x, t) for x in D]
        K = [x for x in D if x != ONE and mul(mul(a, x), a) in D]
        if len(K) != 1 or K[0] in D[:m]:
            continue
        x, k = c, 1
        while x != K[0]:
            x, k = mul(mul(x, t), c), k + 1
        if min(k, m - k) in turns and len(elements([a, b, c], ONE, mul)[1]) == p * (p * p - 1):
            return a, b, c, mul


def main():
    rng = random.Random(3)
    s4 = ((1, 0, 2, 3), (0, 2, 1, 3), (0, 1, 3, 2))
    for q in (1, 2, 4, 5, 7):
        report('S_4 and D_%d' % q, with_dihedral(*s4, pmul, (0, 1, 2, 3), 3, q, rng))
    for turn in (1, 2):
        a, b, c, one = icosahedral(turn)
        for q in (1, 2, 3, 4, 7, 9):
            report('icosahedron and D_%d' % q, with_dihedral(a, b, c, pmul, one, 5, q, rng))
    for p, m, turns, orders in ((7, 7, (1, 2, 3), (1, 2, 4)), (11, 11, (1, 2, 3, 4, 5), (1, 3)), (13, 7, (1, 2, 3), (1, 3)),
                                (17, 9, (1, 2, 4), (1, 2, 4)), (19, 9, (1, 2, 4), (1, 2, 5)), (19, 9, (3,), (1, 2, 5))):
        a, b, c, mul = linear(p, m, turns, rng)
        for q in orders:
            assert gcd(m, q) == 1
            report('PGL(2, %d) and D_%d' % (p, q), with_dihedral(a, b, c, mul, ONE, m, q, rng))
    reserve()
    left = []
    for m in range(3, 2000, 2):
        w = sum(1 for p in range(2, m + 1) if m % p == 0 and all(p % q for q in range(2, p)))
        for k in range(1, (m + 1) // 2):
            if not (m >= 47 or gcd(k, m) == 1 or w == 1 and m >= 23 or m in (9, 15, 21, 33, 35, 39)
                    or m == 45 and (k % 5 == 0 or k % 9 == 0)):
                left.append((m, k))
    print('left (m, k), only if two points on a hexagon have more than 2 common neighbours:', *left)
    assert left == [(45, 3), (45, 6), (45, 12), (45, 21)]


if __name__ == '__main__':
    main()
