"""Sort a plain or burnt stack with the three longest flips, provably close to optimally.

See BURNT_BOUNDS.md for the proofs. Main functions:
  min_swaps(stack, burnt)      -> S*, the least number of flips of n-2 pancakes in any sort
  sort_stack(stack, burnt)     -> list of flip lengths that sorts the stack
Run as a script to check everything (see main()).
"""
import random
import sys
from collections import deque


def flip(p, k, burnt):
    head = p[:k][::-1]
    return (tuple(-x for x in head) if burnt else head) + p[k:]


# ---------- the minimum number of swaps, by minimum cuts ----------

def targets(stack, burnt, mirrored):
    """Target t_i in [0, P) of the pancake in place i, for either reading direction."""
    n = len(stack)
    P = 2 * n if burnt else n
    t = [abs(v) - 1 + (n if v < 0 else 0) for v in stack]
    return [P - 1 - x for x in t] if mirrored else t


def crossings(n, i, j, ei, ej):
    return abs((i - j) // n - (ei - ej) // n)


def swaps_of(e):
    n = len(e)
    return sum(crossings(n, i, j, e[i], e[j]) for i in range(n) for j in range(i + 1, n))


def best_raise(e, P):
    """Set X minimising swaps_of(e + P on X). The function is submodular, so this is a min cut."""
    n = len(e)
    s, t = n, n + 1
    cap = [[0] * (n + 2) for _ in range(n + 2)]
    unary = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            f0 = crossings(n, i, j, e[i], e[j])
            f10 = crossings(n, i, j, e[i] + P, e[j]) - f0
            f01 = crossings(n, i, j, e[i], e[j] + P) - f0
            assert f10 + f01 >= 0          # convexity
            unary[i] += f10                # f10*x_i + f01*x_j - (f10+f01)*x_i*x_j
            unary[j] -= f10
            cap[j][i] += f10 + f01         # = f10*x_i - f10*x_j + (f10+f01)*x_j*(1-x_i)
    for i in range(n):                     # x_i = 1 on the source side
        if unary[i] > 0:
            cap[i][t] += unary[i]
        else:
            cap[s][i] -= unary[i]
    while True:
        par = {s: None}
        q = deque([s])
        while q and t not in par:
            u = q.popleft()
            for v in range(n + 2):
                if cap[u][v] > 0 and v not in par:
                    par[v] = u
                    q.append(v)
        if t not in par:
            return [i for i in range(n) if i in par]
        path, v = [], t
        while par[v] is not None:
            path.append((par[v], v))
            v = par[v]
        w = min(cap[u][v] for u, v in path)
        for u, v in path:
            cap[u][v] -= w
            cap[v][u] += w


def best_lift(t, P):
    """Steepest descent; raising is enough because adding P to every e_i changes nothing."""
    e = list(t)
    cur = swaps_of(e)
    while True:
        X = best_raise(e, P)
        new = list(e)
        for i in X:
            new[i] += P
        val = swaps_of(new)
        if val >= cur:
            return cur, e
        e, cur = new, val


def lifts(stack, burnt):
    P = len(stack) * (2 if burnt else 1)
    return [best_lift(targets(stack, burnt, m), P) for m in (False, True)]


def min_swaps(stack, burnt):
    return min(val for val, _ in lifts(stack, burnt))


# ---------- the sorting sequence ----------

def swap_order(e):
    """Gaps c (between places c-1 and c, any integer) in an order that sorts the lift e."""
    n = len(e)
    a = list(e)            # one period; place i + mn holds a[i] + mn
    out = []

    def get(i):
        return a[i % n] + (i // n) * n

    def swap(c):
        x, y = get(c - 1), get(c)
        assert x > y       # only inverted neighbours are swapped
        a[(c - 1) % n] = y - ((c - 1) // n) * n
        a[c % n] = x - (c // n) * n
        out.append(c)

    def exchange(lo, mid, hi):
        """Exchange blocks [lo,mid) and [mid,hi), layer by layer, alternating direction."""
        q, r = mid - lo, hi - mid
        if not q or not r:
            return
        for layer in range(q + r - 1):
            # layer holds the swaps (u, v), u + v = layer, at gap mid - u + v
            cs = [mid - u + (layer - u) for u in range(q) if 0 <= layer - u < r]
            for c in sorted(cs, reverse=bool(layer % 2)):
                swap(c)

    def merge(lo, mid, hi):
        if lo == mid or mid == hi or get(mid - 1) < get(mid):
            return
        size = hi - lo
        order = sorted(range(lo, hi), key=get)
        low = order[:size // 2]
        x1 = sum(1 for i in low if i < mid)
        y1 = len(low) - x1
        exchange(lo + x1, mid, mid + y1)
        cut = lo + x1 + y1
        merge(lo, lo + x1, cut)
        merge(cut, cut + (mid - lo - x1), hi)

    def msort(lo, hi):
        if hi - lo > 1:
            m = (lo + hi) // 2
            msort(lo, m)
            msort(m, hi)
            merge(lo, m, hi)

    msort(0, n)
    lo, rounds = 0, 0
    while get(lo + n - 1) - get(lo) > n:
        h = n // 2
        merge(lo + h, lo + n, lo + n + h)
        lo += h
        rounds += 1
    return out, rounds


def walk(p, ph, q, qh):
    """Steps of 0 or 1, alternating direction, from gap p (next step ph=+1/-1) to (q, qh)."""
    m = 0 if ph == qh else 1
    d = (q - p) * ph
    while not -(m // 2) <= d <= (m + 1) // 2:
        m += 2
    steps = []
    fwd, back = max(d, 0), max(-d, 0)
    for i in range(m):
        if i % 2 == 0:
            steps.append(1 if fwd else 0)
            fwd = max(fwd - 1, 0)
        else:
            steps.append(1 if back else 0)
            back = max(back - 1, 0)
    return steps


def sort_stack(stack, burnt):
    n = len(stack)
    goal = tuple(range(1, n + 1))
    best = None
    for _, e in lifts(stack, burnt):
        order, _ = swap_order(e)
        # The stack is what lies ahead, reading right. The first flip turns, so it steps left.
        p, ph, steps = 0, -1, []
        for c in order:
            a, b = walk(p, ph, c - 1, 1), walk(p, ph, c + 1, -1)
            if len(a) <= len(b):
                steps += a + [2]
                p, ph = c + 1, -1
            else:
                steps += b + [2]
                p, ph = c - 1, 1
        cur = tuple(stack)
        for k in steps:
            cur = flip(cur, n - k, burnt)
        tail = finish(cur, burnt, goal)
        if tail is None:
            raise AssertionError("not a rotation or mirror image of the sorted stack")
        flips = [n - k for k in steps] + tail
        if best is None or len(flips) < len(best):
            best = flips
    return best


def finish(cur, burnt, goal):
    """The flips n and n-1 alone move the stack round one cycle; take the shorter way."""
    n = len(cur)
    found = None
    for first in (0, 1):
        x, seq = cur, []
        for i in range(4 * n + 1):
            if x == goal:
                if found is None or len(seq) < len(found):
                    found = seq
                break
            k = n - (first + i) % 2
            x = flip(x, k, burnt)
            seq = seq + [k]
    return found


# ---------- checks ----------

def bfs(n, burnt):
    start = tuple(range(1, n + 1))
    dist = {start: 0}
    q = deque([start])
    while q:
        p = q.popleft()
        for k in (n, n - 1, n - 2):
            r = flip(p, k, burnt)
            if r not in dist:
                dist[r] = dist[p] + 1
                q.append(r)
    swaps = {start: 0}
    q = deque([start])
    while q:
        p = q.popleft()
        for k in (n, n - 1, n - 2):
            r, w = flip(p, k, burnt), swaps[p] + (k == n - 2)
            if w < swaps.get(r, 10 ** 9):
                swaps[r] = w
                (q.append if k == n - 2 else q.appendleft)(r)
    return dist, swaps


def check(stack, burnt):
    n = len(stack)
    flips = sort_stack(stack, burnt)
    p = tuple(stack)
    for k in flips:
        assert k in (n, n - 1, n - 2)
        p = flip(p, k, burnt)
    assert p == tuple(range(1, n + 1))
    return len(flips)


def main():
    random.seed(1)
    for burnt, sizes in ((False, range(4, 8)), (True, range(3, 7))):
        name = "burnt" if burnt else "plain"
        for n in sizes:
            dist, swaps = bfs(n, burnt)
            states = list(dist)
            if len(states) > 4000:
                states = random.sample(states, 4000)
            worst = 0
            for p in states:
                assert min_swaps(p, burnt) == swaps[p], p
                assert dist[p] >= 2 * swaps[p] - 1
                worst = max(worst, check(p, burnt) - dist[p])
            print(f"{name} n={n}: {len(states)} of {len(dist)} stacks, S* and lower bound agree "
                  f"with search, all sorted, at most {worst} flips over the true distance", flush=True)
    for burnt in (False, True):
        for n in (10, 20, 40, 60):
            over, ratio, rounds = 0, 0, 0
            trials = 10 if n <= 40 else 3
            for _ in range(trials):
                p = list(range(1, n + 1))
                random.shuffle(p)
                if burnt:
                    p = [x * random.choice((1, -1)) for x in p]
                length, s = check(p, burnt), min_swaps(p, burnt)
                over = max(over, length - 2 * s)
                ratio = max(ratio, length / (2 * s - 1))
                rounds = max([rounds] + [swap_order(e)[1] for _, e in lifts(p, burnt)])
            print(f"{'burnt' if burnt else 'plain'} n={n}: {trials} random stacks sorted, "
                  f"flips - 2S* <= {over}, flips / lower bound <= {ratio:.3f}, "
                  f"circle rounds <= {rounds}", flush=True)


if __name__ == "__main__":
    sys.exit(main())
