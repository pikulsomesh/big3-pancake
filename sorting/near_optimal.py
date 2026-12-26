#!/usr/bin/env python3
"""Sort a stack with the flips n, n-1, n-2 using at most 2M + O(n log^2 n) flips.

M is the least number of swaps of circular neighbours that puts the circle of
pancakes into sorted cyclic order, in either direction. Every flip sequence
needs at least 2M - 1 flips, so the answer is optimal up to a lower-order term.
See THEOREM.md for the model and the proof.

Usage: near_optimal.py N [SEED]      random stack of N pancakes
"""
import random
import sys


def lifts(p):
    """Yield, for every direction and rotation of the sorted circle, the target
    positions t[i] (on the line) of the pancake at position i, with sum(t[i]-i)=0
    and all displacements t[i]-i within n of each other."""
    n = len(p)
    for sign in (1, -1):
        for r in range(n):
            d = [(sign * p[i] + r - i) % n for i in range(n)]
            wraps, rest = divmod(sum(d), n)
            assert rest == 0
            for i in sorted(range(n), key=lambda i: -d[i])[:wraps]:
                d[i] -= n
            yield [i + d[i] for i in range(n)]


def crossings(t):
    """Least number of circular neighbour swaps that realise the lift t."""
    n, total = len(t), 0
    for i in range(n):
        for j in range(i + 1, n):
            total += abs((t[j] - t[i]) // n)
    return total


def min_swaps(p):
    """(M, best lift)."""
    return min(((crossings(t), t) for t in lifts(p)), key=lambda x: x[0])


def diagram(rows, base, out, top=0):
    """Swap order for a Young diagram: cell (a, b) is a swap at gap base+b-a.
    Take a rectangle of half the rows, then the two remaining diagrams."""
    rows = [r for r in rows if r > 0]
    if not rows:
        return
    a0 = (len(rows) + 1) // 2
    b0 = rows[a0 - 1]
    for level in range(a0 + b0 - 1):
        cells = range(max(0, level - a0 + 1), min(b0 - 1, level) + 1)  # b values
        for b in cells if level % 2 == 0 else reversed(cells):
            out.append(base + 2 * b - level)
    diagram([r - b0 for r in rows[:a0 - 1]], base + b0, out)
    diagram(rows[a0:], base - a0, out)


def swap_order(t):
    """A shortest list of swap positions realising the lift t."""
    n, out = len(t), []

    def merge_sort(lo, hi):
        if hi - lo < 2:
            return t[lo:hi]
        mid = (lo + hi) // 2
        left, right = merge_sort(lo, mid), merge_sort(mid, hi)
        diagram([sum(x > y for y in right) for x in reversed(left)], mid - 1, out)
        return sorted(left + right)

    window = merge_sort(0, n)
    # swaps across the cut: x passes the next copy (y + n) of y
    diagram([sum(x > y + n for y in window) for x in reversed(window)], n - 1, out)
    return [g % n for g in out]


def travel(d):
    """Moves from sign + over distance d without swapping, at least one flip.
    Returns the shortest flip words of odd and of even length (None if none)."""
    if d >= 2:
        odd = "A" + "BA" * (d - 2)
    elif d == 1:
        odd = "B"
    else:
        odd = "B" + "AB" * (1 - d)
    return odd, ("AB" * d if d > 0 else "BA" * -d) or None


def flips_for(p, gaps):
    """Shortest flip word that performs the given swaps in the given order,
    starting from stack p, and ends at the sorted stack."""
    n = len(p)
    circle = list(p)
    for g in gaps:
        circle[g], circle[(g + 1) % n] = circle[(g + 1) % n], circle[g]
    up = (circle.index(1) + 1) % n == circle.index(2)
    end_sign = 1 if up else -1
    end_gap = (circle.index(1) - 2) % n if up else (circle.index(1) + 1) % n

    states = {1: (0, None)}              # sign -> (cost, linked list of words)
    at = n - 2
    stops = [(g, "C", 0) for g in gaps] + [(end_gap, "", end_sign)]
    for idx, (g, tail, need) in enumerate(stops):
        new = {}
        for s, (cost, words) in states.items():
            options = []
            if g == at and (idx == 0 or not tail):
                options.append("")
            for d in ((g - at) % n, (g - at) % n - n):
                options += [w for w in travel(s * d) if w]
            for w in options:
                w += tail
                s2 = s if len(w) % 2 == 0 else -s
                if need and s2 != need:
                    continue
                if s2 not in new or cost + len(w) < new[s2][0]:
                    new[s2] = (cost + len(w), (words, w))
        states, at = new, g
    words, parts = min(states.values(), key=lambda x: x[0])[1], []
    while words:
        words, w = words
        parts.append(w)
    return "".join(reversed(parts))


def solve(p):
    m, t = min_swaps(p)
    gaps = swap_order(t)
    assert len(gaps) == m
    return m, flips_for(p, gaps)


def apply(p, word):
    n, p = len(p), list(p)
    for f in word:
        k = n - "ABC".index(f)
        p[:k] = p[:k][::-1]
    return p


if __name__ == "__main__":
    n = int(sys.argv[1])
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    stack = list(range(1, n + 1))
    rng.shuffle(stack)
    m, word = solve(stack)
    assert apply(stack, word) == list(range(1, n + 1))
    print(f"n={n} M={m} lower bound={2*m-1} flips={len(word)} excess over 2M={len(word)-2*m}")
