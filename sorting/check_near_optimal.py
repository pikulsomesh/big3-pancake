#!/usr/bin/env python3
"""For every stack with n = 5..N (default 7): M agrees with breadth-first search
over circular swaps, the constructed word sorts, and 2M-1 <= exact distance <= word."""
import sys
from itertools import permutations
from near_optimal import apply, solve


def bfs(starts, moves):
    dist = {s: 0 for s in starts}
    queue = list(starts)
    for v in queue:
        for w in moves(v):
            if w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist


def circular_swaps(p):
    for g in range(len(p)):
        q = list(p)
        h = (g + 1) % len(p)
        q[g], q[h] = q[h], q[g]
        yield tuple(q)


for n in range(5, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 8):
    ident = tuple(range(1, n + 1))
    exact = bfs([ident], lambda p: [p[:k][::-1] + p[k:] for k in (n, n - 1, n - 2)])
    images = [c[r:] + c[:r] for c in (ident, ident[::-1]) for r in range(n)]
    swaps = bfs(images, circular_swaps)
    worst = total = 0
    for p in permutations(ident):
        m, word = solve(list(p))
        assert m == swaps[p], (p, m, swaps[p])
        assert apply(p, word) == list(ident), p
        assert 2 * m - 1 <= exact[p] <= len(word), p
        worst = max(worst, len(word) - exact[p])
        total += len(word) - exact[p]
    print(f"n={n}: all {len(exact)} stacks pass; constructed minus exact: "
          f"max {worst}, mean {total/len(exact):.2f}; max exact - 2M = "
          f"{max(exact[p] - 2*swaps[p] for p in exact)}")
