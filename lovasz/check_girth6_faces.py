"""Section 7 of GIRTH6.md: cubic graph, bands with given twists, free cyclic order at each vertex.

Uses the hexagon model: positions p and p+3 of a hexagon are the two sides of one band.
Prints, for each graph, the largest value over the twist patterns of the least number of faces.
"""
import itertools
import random


def lcf(n, jumps):
    edges = set()
    for i in range(n):
        edges.add(frozenset((i, (i + 1) % n)))
        edges.add(frozenset((i, (i + jumps[i % len(jumps)]) % n)))
    return [tuple(e) for e in edges]


def partner(i, choice):
    """Neighbour of position i in the matching a (choice 0) or b (choice 1)."""
    if choice == 0:
        return i ^ 1
    return (i - 1) % 6 if i % 2 == 0 else (i + 1) % 6


def least_faces(edges, twists):
    n = max(map(max, edges)) + 1
    incident = [[] for _ in range(n)]
    for k, (u, v) in enumerate(edges):
        incident[u].append(k)
        incident[v].append(k)
    link = {}
    for k, (u, v) in enumerate(edges):
        i, j = incident[u].index(k), incident[v].index(k)
        for side in (0, 3):
            p, q = (u, i + side), (v, (j + side + 3 * twists[k]) % 6)
            link[p], link[q] = q, p
    best = len(link)
    for choice in itertools.product((0, 1), repeat=n):
        seen, faces = set(), 0
        for start in link:
            if start in seen:
                continue
            faces += 1
            w = start
            while w not in seen:
                seen.add(w)
                w = (w[0], partner(w[1], choice[w[0]]))
                seen.add(w)
                w = link[w]
        best = min(best, faces)
        if best == 1:
            break
    return best


if __name__ == "__main__":
    random.seed(1)
    k4, k33, heawood = lcf(4, [2]), lcf(6, [3]), lcf(14, [5, -5])
    for name, g in (("K4", k4), ("K3,3", k33)):
        patterns = itertools.product((0, 1), repeat=len(g))
        print(name, "all twist patterns:", max(least_faces(g, t) for t in patterns))
    sample = [[random.randrange(2) for _ in heawood] for _ in range(40)]
    print("Heawood, 40 random patterns:", max(least_faces(heawood, t) for t in sample))
