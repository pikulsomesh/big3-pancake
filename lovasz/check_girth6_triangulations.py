"""Section 7 of GIRTH6.md: truncations of arc-transitive triangulations, two hexagons at each vertex.

Random groups <r0, r1, r2> of permutations with r0 r2 = r2 r0 and (r0 r1)^3 = 1: the flags of a
regular map of type {3, l}. Vertices of X are the arcs, the cosets of <r2>. Every hexagon chooses
the edges it shares with other hexagons (a) or the other three (b); local search for few cycles.
Arguments: seed, seconds.
"""
import random
import sys
import time
from collections import Counter


def mul(p, q):
    return tuple(q[i] for i in p)


def order(p, e):
    q, k = p, 1
    while q != e:
        q, k = mul(q, p), k + 1
    return k


def involution(d, r=random):
    p, s = list(range(d)), r.sample(range(d), d)
    for i in range(r.randint(1, d // 2)):
        p[s[2 * i]], p[s[2 * i + 1]] = s[2 * i + 1], s[2 * i]
    return tuple(p)


def group(gens, e, cap):
    index, elements = {e: 0}, [e]
    for g in elements:
        for s in gens:
            k = mul(g, s)
            if k not in index:
                if len(elements) >= cap:
                    return None, None
                index[k] = len(elements)
                elements.append(k)
    return index, elements


def cycles(partner, choice, hexagon_of, link):
    label, count = [-1] * len(link), 0
    for start in range(len(link)):
        if label[start] >= 0:
            continue
        x = start
        while label[x] < 0:
            label[x] = count
            x = partner[choice[hexagon_of[x]]][x]
            label[x] = count
            x = link[x]
        count += 1
    return count, label


def search(partner, hexagons, hexagon_of, link, goal):
    n, best = len(hexagons), None
    for _ in range(20):
        choice = [random.randrange(2) for _ in range(n)]
        c, label = cycles(partner, choice, hexagon_of, link)
        stall = 0
        while c > goal and stall < 60 * n:
            counts = [len({label[x] for x in h}) for h in hexagons]
            top = max(counts)
            pool = [i for i in range(n) if counts[i] == 3] or [i for i in range(n) if counts[i] > 1]
            if not pool or top == 1:
                pool = range(n)
            i = random.choice(pool)
            choice[i] ^= 1
            c2, label2 = cycles(partner, choice, hexagon_of, link)
            if c2 <= c:
                stall = 0 if c2 < c else stall + 1
                c, label = c2, label2
            else:
                choice[i] ^= 1
                stall += 1
        best = c if best is None else min(best, c)
        if best <= goal:
            break
    return best


def main(seed, seconds):
    random.seed(seed)
    end, result, seen = time.time() + seconds, Counter(), 0
    while time.time() < end:
        d = random.randint(6, 12)
        e = tuple(range(d))
        r0, r1 = involution(d), involution(d)
        if order(mul(r0, r1), e) != 3:
            continue
        r2 = next((r for r in (involution(d) for _ in range(300)) if r != r0 and mul(r, r0) == mul(r0, r)), None)
        if r2 is None or order(mul(r1, r2), e) < 7:
            continue
        index, elements = group((r0, r1, r2), e, 3000)
        if index is None:
            continue
        # flags are elements; a flag also names the pair (arc, triangle), a copy of a vertex of X
        right = [[index[mul(g, r)] for g in elements] for r in (r0, r1, r2)]
        a, b, link = right
        hexagon_of, hexagons = [-1] * len(a), []
        for x in range(len(a)):
            if hexagon_of[x] < 0:
                h, y = [], x
                while hexagon_of[y] < 0:
                    hexagon_of[y] = len(hexagons)
                    h.append(y)
                    y = a[y]
                    hexagon_of[y] = len(hexagons)
                    h.append(y)
                    y = b[y]
                hexagons.append(h)
        side, stack, orientable = {0: 0}, [0], True
        for x in stack:
            for y in (a[x], b[x], link[x]):
                if y not in side:
                    side[y] = 1 - side[x]
                    stack.append(y)
                elif side[y] == side[x]:
                    orientable = False
        n = len(hexagons)
        expected = 2 if orientable and n % 4 == 0 else 1
        best = search((a, b), hexagons, hexagon_of, link, expected)
        result["orientable" if orientable else "non-orientable", f"n = {n % 4} mod 4", f"cycles {best}"] += 1
        assert best == expected, (r0, r1, r2, best)
        seen = max(seen, len(a) // 2)
    for key, value in sorted(result.items()):
        print(*key, value, sep=", ")
    print("largest graph:", seen, "vertices")


if __name__ == "__main__":
    main(int(sys.argv[1]), float(sys.argv[2]))
