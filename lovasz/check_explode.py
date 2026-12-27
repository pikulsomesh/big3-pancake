#!/usr/bin/env python3
"""Check EXPLODE.md on random small groups.

Explode one point, count the cycles that are left, and join them by switching random hexagons
away from the point, never to a larger number of cycles. Every Hamilton cycle found is walked.
Usage: check_explode.py [seconds] [seed]; default 40 seconds.
"""
import random
import sys
import time

LIMIT = float(sys.argv[1]) if len(sys.argv) > 1 else 40
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)


def involution(n):
    order, p = random.sample(range(n), n), list(range(n))
    for i in range(random.randint(1, n // 2)):
        x, y = order[2 * i], order[2 * i + 1]
        p[x], p[y] = y, x
    return tuple(p)


def times(p, q):
    return tuple(q[i] for i in p)


def tables(gens, limit):
    one = tuple(range(len(gens[0])))
    found, elems, right = {one: 0}, [one], ([], [], [])
    for g in elems:
        for s in range(3):
            h = times(g, gens[s])
            if h not in found:
                if len(elems) == limit:
                    return None
                found[h] = len(elems)
                elems.append(h)
            right[s].append(found[h])
    return right


def label(near):
    """Number the components of the graph with the neighbour lists `near`."""
    name, count = [-1] * len(near), 0
    for start in range(len(near)):
        if name[start] < 0:
            stack, name[start] = [start], count
            while stack:
                for y in near[stack.pop()]:
                    if name[y] < 0:
                        name[y] = count
                        stack.append(y)
            count += 1
    return name, count


def is_bipartite(right):
    side = {0: 0}
    stack = [0]
    while stack:
        g = stack.pop()
        for r in right:
            if r[g] not in side:
                side[r[g]] = 1 - side[g]
                stack.append(r[g])
            elif side[r[g]] == side[g]:
                return None
    return side


def around(near, hexagon):
    """The number of cycles that meet the hexagon."""
    name = set()
    count = 0
    for start in hexagon:
        if start in name:
            continue
        count += 1
        last, g = start, near[start][0]
        name.add(start)
        while g != start:
            name.add(g)
            x, y = near[g]
            last, g = g, y if x == last else x
    return count


def join(near, hexagons, count, A, B, tries=6000):
    """Switch random hexagons, never to more cycles; True if one cycle is left."""
    near = [tuple(x) for x in near]
    for _ in range(tries):
        h = random.choice(hexagons)
        old, before = [near[g] for g in h], around(near, h)
        for g in h:                     # exchange the edges a and b; the third edge stays
            x, y = near[g]
            near[g] = (B[g] if x == A[g] else A[g] if x == B[g] else x,
                       B[g] if y == A[g] else A[g] if y == B[g] else y)
        after = around(near, h)
        if after > before:
            for g, e in zip(h, old):
                near[g] = e
            continue
        count += after - before
        if count == 1:
            return label(near)[1] == 1
    return False


seen, counted, walked, stuck, end = set(), 0, 0, [], time.time() + LIMIT
while time.time() < end:
    n = random.randint(5, 10)
    a, b, c = (involution(n) for _ in range(3))
    one = tuple(range(n))
    ab = times(a, b)
    if ab == one or times(ab, times(ab, ab)) != one or c in (a, b):
        continue
    right = tables((a, b, c), 3000)
    side = right and is_bipartite(right)
    if not side:
        continue
    A, B, C = right
    size = len(A)
    point, v = label([(B[g], C[g]) for g in range(size)])
    m = size // v // 2
    home = [g for g in range(size) if point[g] == point[0]]
    fixed = [x for x in home if point[A[x]] == point[A[0]]]
    d = len({point[A[x]] for x in home})
    if point[A[0]] == point[0] or m % 2 or v % 2 or any(side[x] for x in fixed):
        continue
    key = size, m, d, len(fixed)
    if key in seen:
        continue
    seen.add(key)
    near = [(B[g], C[g]) for g in range(size)]
    free = []
    for g in range(size):
        if side[g]:
            continue
        h = [g]
        for r in (A, B, A, B, A):
            h.append(r[h[-1]])
        if any(point[x] == point[0] for x in h):
            for x in h:
                near[x] = (A[x], B[x]) if point[x] == point[0] else (A[x], C[x])
        elif g == min(h[::2]):
            free.append(h)
    count = label(near)[1]
    assert count == (v - 1 - d // 2 if len(fixed) % 2 else v - 1), key
    counted += 1
    if size <= 1000:
        if join(near, free, count, A, B):
            walked += 1
        else:
            stuck.append(key)
print(counted, "groups, the number of cycles after the explosion is always as stated")
print(walked, "Hamilton cycles completed and walked; not completed for (|G|, |bc|, d, |K|) in", stuck)
