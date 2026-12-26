"""Conjecture in KLEIN.md: a connected graph with minimum degree >= 3 has a spanning tree T with
det(I + A(T)) odd. Random graphs, few edges. Usage: python3 check_odd_trees.py [seed] [seconds]"""
import random, sys, time
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
rng = random.Random(seed); start = time.time(); limit = float(sys.argv[2]) if len(sys.argv) > 2 else 40
def odd(rows):
    piv = {}
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
        if not v: return False
    return True
def random_tree(n, E):
    p = list(range(n)); rows = [1 << i for i in range(n)]; left = n - 1
    def f(x):
        while p[x] != x: x = p[x]
        return x
    for a, b in rng.sample(E, len(E)):
        x, y = f(a), f(b)
        if x != y: p[x] = y; rows[a] |= 1 << b; rows[b] |= 1 << a; left -= 1
    return rows if left == 0 else None
count = worst = 0
while time.time() - start < limit:
    n = rng.randint(4, 24); deg = [0] * n; E = set()
    while min(deg) < 3:                                      # add edges only where they are needed
        x = min(range(n), key=lambda i: (deg[i], rng.random()))
        c = [y for y in range(n) if y != x and (min(x, y), max(x, y)) not in E]
        near = [y for y in c if abs(y - x) <= 4] if rng.random() < .6 else c   # chain-like graphs too
        y = min(near or c, key=lambda i: (deg[i], rng.random()))
        E.add((min(x, y), max(x, y))); deg[x] += 1; deg[y] += 1
    E = list(E)
    if random_tree(n, E) is None: continue
    t = 1
    while not odd(random_tree(n, E)):
        t += 1
        if t > 20000: print('no tree found', n, sorted(E)); break
    count += 1; worst = max(worst, t)
print(seed, 'graphs', count, 'most random trees needed', worst)
