#!/usr/bin/env python3
"""Check RING_WORDS.md: walk the words of Theorems A and A' edge by edge.

No arguments; about a minute.
"""
from math import gcd

A, B, C = 0, 1, 2
STEP = {"A": (B, A, B, A, B, C), "B": (A, B, A, B, A, C)}


def tables(gens):
    """Tables of right multiplication by a, b, c."""
    one = tuple(range(len(gens[0])))
    found, elems, right = {one: 0}, [one], [[], [], []]
    for g in elems:
        for s in range(3):
            h = tuple(g[i] for i in gens[s])
            if h not in found:
                found[h] = len(elems)
                elems.append(h)
            right[s].append(found[h])
    return right


def family(n, p, q):
    third = pow(3, -1, n)
    w = ((2 * p + q) * third % n, (p + 2 * q) * third % n)
    pts = [(i, j) for i in range(n) for j in range(n)]
    index = {v: i for i, v in enumerate(pts)}
    maps = (lambda x, y: ((y - x) % n, y),
            lambda x, y: (x, (x - y) % n),
            lambda x, y: ((w[0] - x) % n, (w[1] - y) % n))
    perms = ((0, 1, 3, 2), (2, 1, 0, 3), (0, 2, 1, 3))
    k = len(pts)
    return tables([[index[f(*v)] for v in pts] + [k + i for i in s]
                   for f, s in zip(maps, perms)])


def is_hamilton(right, steps, times):
    seen, g = set(), 0
    for _ in range(times):
        for t in steps:
            for s in STEP[t]:
                if g in seen:
                    return False
                seen.add(g)
                g = right[s][g]
    return g == 0 and len(seen) == len(right[0])


def rings(n):
    return "B" + "A" * (6 * n - 2) + "B", "A" + "B" * (6 * n - 2) + "A"


walked = 0
for n in (5, 7, 11, 13):
    x, y = rings(n)
    for q in range(2, n):
        right = family(n, 1, q)
        assert len(right[0]) == 144 * n * n and is_hamilton(right, x + y, 2 * n), (n, q)
        walked += 1
for n in (10, 14):
    x, y = rings(n)
    for p in (1, 3):
        for q in range(1, n):
            if gcd(q, n) == 1 and gcd(q - p, n // 2) == 1:
                right = family(n, p, q)
                assert len(right[0]) == 144 * n * n
                assert is_hamilton(right, x + x + y + y, n), (n, p, q)
                walked += 1
print(walked, "groups, every word is a Hamilton cycle")

given = tables([
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 30, 31, 32, 33, 34, 25, 26, 27, 28, 29, 20, 21, 22, 23, 24, 15, 16, 17, 18, 19, 36, 35],
    [20, 21, 22, 23, 24, 15, 16, 17, 18, 19, 10, 11, 12, 13, 14, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 35],
    [4, 3, 2, 1, 0, 5, 9, 8, 7, 6, 15, 19, 18, 17, 16, 10, 14, 13, 12, 11, 20, 24, 23, 22, 21, 28, 27, 26, 25, 29, 30, 34, 33, 32, 31, 36, 35]
])
# breadth-first numbering agrees exactly if a, b, c correspond under an isomorphism
assert given == family(5, 1, 2)
print("F(5; 1, 2) is the given group of order 3600")
