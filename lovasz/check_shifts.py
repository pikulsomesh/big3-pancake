#!/usr/bin/env python3
"""Checks for SHIFTS.md: a graph with a transitive group of shifts that is not a Cayley graph.

A5 acts on the 20 cosets of a subgroup K of order 3. Join p to s.p for the 12
conjugates s of the 5-cycle (0 1 2 3 4) in A5 (half of the elements of order 5).
The script computes all automorphisms of the graph by backtracking and looks for a subgroup of
order 20 that acts regularly. There is none, so by Sabidussi's theorem the graph is not a Cayley graph.
Every group of order 20 has two generators, so pairs of elements are enough. Plain Python, a second.
"""
from itertools import permutations


def mul(a, b):
    return tuple(a[i] for i in b)


def inverse(a):
    return tuple(a.index(i) for i in range(len(a)))


def even(p):
    return sum(p[i] > p[j] for i in range(5) for j in range(i + 1, 5)) % 2 == 0


def main():
    A5 = [p for p in permutations(range(5)) if even(p)]
    k = (1, 2, 0, 3, 4)
    K = [(0, 1, 2, 3, 4), k, mul(k, k)]
    cosets = sorted({tuple(sorted(mul(g, h) for h in K)) for g in A5})
    index = {g: i for i, c in enumerate(cosets) for g in c}
    n = len(cosets)

    def act(g):
        return tuple(index[mul(g, c[0])] for c in cosets)

    five = (1, 2, 3, 4, 0)
    S = [act(t) for t in {mul(mul(g, five), inverse(g)) for g in A5}]
    adj = [{s[v] for s in S} for v in range(n)]
    assert n == 20 and len(S) == 12
    assert all(v not in adj[v] and all(v in adj[w] for w in adj[v]) for v in range(n))
    # every element of S is an automorphism, and moves each vertex to a neighbour
    assert all({s[w] for w in adj[v]} == adj[s[v]] and s[v] in adj[v] for s in S for v in range(n))
    # S generates a transitive group: the graph is connected
    seen, todo = {0}, [0]
    while todo:
        for w in adj[todo.pop()] - seen:
            seen.add(w)
            todo.append(w)
    assert len(seen) == n

    auts = []

    def extend(img):
        v = len(img)
        if v == n:
            auts.append(tuple(img))
            return
        for w in range(n):
            if w not in img and all((u in adj[v]) == (img[u] in adj[w]) for u in range(v)):
                extend(img + [w])

    extend([])
    # regular subgroups consist of elements without fixed points, apart from the identity
    free = [a for a in auts if all(a[v] != v for v in range(n))]
    regular = 0
    for a in free:
        for b in free:
            group, todo = {a, b}, [a, b]
            while todo and len(group) <= n:
                x = todo.pop()
                for y in (mul(x, a), mul(x, b)):
                    if y not in group:
                        group.add(y)
                        todo.append(y)
            if len(group) == n and len({g[0] for g in group}) == n:
                regular += 1
    print(f"vertices {n}, valency {len(adj[0])}, automorphisms {len(auts)}, "
          f"pairs generating a regular subgroup {regular}")
    assert regular == 0


main()
