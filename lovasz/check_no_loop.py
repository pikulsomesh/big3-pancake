#!/usr/bin/env python3
"""Groups with (ab)^3 = 1 in which no loop of TWO_POINTS.md works (section 5 there).

For each group and each side (a and b exchanged) this lists every closed walk
a x1 a x2 ... a xr = 1, xi in {b, c}, with r different points, and tests by rank
over a prime field (twice) whether the triples off the walk contain the forest.
No arguments; a few seconds.
"""
import random

P = (1 << 61) - 1


def spans(trs, k):
    """True only if some triples form a forest on k points that joins everything."""
    if k % 2 == 0:
        return False
    M = [[0] * k for _ in range(k)]
    for x, y, z in trs:
        r = random.randrange(1, P)
        for i, j in ((x, y), (y, z), (z, x)):
            M[i][j] += r
            M[j][i] -= r
    rank = 0
    for col in range(k):
        piv = next((i for i in range(rank, k) if M[i][col] % P), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = pow(M[rank][col], -1, P)
        for i in range(rank + 1, k):
            f = M[i][col] * inv % P
            if f:
                M[i] = [(p - f * q) % P for p, q in zip(M[i], M[rank])]
        rank += 1
    return rank == k - 1


GROUPS = {
    192: ([1,0,3,2,5,4,7,6,9,8,11,10,13,12], [5,2,1,4,3,0,11,8,7,10,9,6,13,12],
          [8,1,9,11,7,5,6,4,0,2,10,3,13,12]),
    3600: ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,30,31,32,33,34,25,26,27,28,29,20,21,22,23,24,15,16,17,18,19,36,35],
           [20,21,22,23,24,15,16,17,18,19,10,11,12,13,14,5,6,7,8,9,0,1,2,3,4,25,26,27,28,29,30,31,32,33,34,36,35],
           [4,3,2,1,0,5,9,8,7,6,15,19,18,17,16,10,14,13,12,11,20,24,23,22,21,28,27,26,25,29,30,34,33,32,31,36,35]),
    96: ([1,0,3,2,4,6,5,7,9,8], [1,0,2,4,3,6,5,7,9,8], [5,1,2,7,4,0,6,3,9,8]),
}


def tables(gens):
    one = tuple(range(len(gens[0])))
    index, elems, right = {one: 0}, [one], [[], [], []]
    for e in elems:
        for s in range(3):
            w = tuple(gens[s][x] for x in e)
            if w not in index:
                index[w] = len(elems)
                elems.append(w)
            right[s].append(index[w])
    return right


def test(gens):
    """Number of points, closed walks with different points, how many work, their lengths."""
    a, b, c = tables(gens)
    point, v = [-1] * len(a), 0
    for g in range(len(a)):
        if point[g] < 0:
            while point[g] < 0:
                point[g] = point[b[g]] = v
                g = c[b[g]]
            v += 1
    triples = {tuple(sorted({point[g], point[a[g]], point[a[b[g]]]})) for g in range(len(a))}
    walks = []

    def extend(g, seen, word):
        for letter, step in (("b", b), ("c", c)):
            h = step[a[g]]
            if h == 0:
                walks.append(word + letter)
            elif point[h] not in seen:
                extend(h, seen | {point[h]}, word + letter)

    extend(0, {point[0]}, "")
    tested, works, lengths = 0, 0, set()
    for word in walks:
        r = len(word)
        if r % 2 and len(set(word)) == 1:
            continue  # one letter, odd: parity is a real obstruction
        g, special = 0, {}
        for letter in word:
            g = (b if letter == "b" else c)[a[g]]
            special[point[g]] = ("*", letter if r % 2 else "")
        if len(special) != r:
            continue
        tested += 1
        lengths.add(r)
        ids = {}
        for p in range(v):
            ids.setdefault(special.get(p, p), len(ids))
        free = [[ids[special.get(p, p)] for p in t]
                for t in triples if sum(p in special for p in t) <= 1]
        works += any(spans(free, len(ids)) for _ in range(2))
    return len(a), v, tested, works, sorted(lengths)


for order, (a, b, c) in GROUPS.items():
    for name, gens in (("a, b, c", (a, b, c)), ("b, a, c", (b, a, c))):
        n, v, tested, works, lengths = test(gens)
        assert n == order
        print(f"|G| = {n}, {name}: {v} points, {tested} loops, {works} work, lengths {lengths}")
