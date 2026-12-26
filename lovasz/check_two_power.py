"""Checks for TWO_POWER.md. Usage: python3 check_two_power.py [seed] [seconds]

Random involutions a, b, c in S_5..S_14 with aba a reflection of <b,c>, a not in <b,c>.
A random spanning tree of the graph of lines is switched and the cycles are counted by walking:
1. |ab| a power of 2: there must be exactly one cycle (the theorem);
2. other orders: only reported, one cycle is not promised.
"""
import random, sys, time
from collections import Counter

def mul(p, q): return tuple(q[i] for i in p)          # first p, then q
def order(p):
    e, k, x = tuple(range(len(p))), 1, p
    while x != e: x = mul(x, p); k += 1
    return k
def involution(n, rng):
    p, pts = list(range(n)), list(range(n)); rng.shuffle(pts)
    for i in range(rng.randint(1, n // 2)):
        x, y = pts[2 * i], pts[2 * i + 1]; p[x], p[y] = y, x
    return tuple(p)
def cayley(gens, cap):
    e = tuple(range(len(gens[0]))); index, elems, right, i = {e: 0}, [e], [[] for _ in gens], 0
    while i < len(elems):
        for j, s in enumerate(gens):
            y = mul(elems[i], s)
            if y not in index:
                if len(elems) >= cap: return None
                index[y] = len(elems); elems.append(y)
            right[j].append(index[y])
        i += 1
    return right
def blocks(right, js, N):
    comp, k = [-1] * N, 0
    for s in range(N):
        if comp[s] < 0:
            stack = [s]; comp[s] = k
            while stack:
                x = stack.pop()
                for j in js:
                    y = right[j][x]
                    if comp[y] < 0: comp[y] = k; stack.append(y)
            k += 1
    return comp, k

def main(seed, seconds):
    rng, stop, seen = random.Random(seed), time.time() + seconds, set()
    count, orders, largest = Counter(), Counter(), 0
    while time.time() < stop:
        n = rng.randint(5, 14)
        a, b, c = (involution(n, rng) for _ in range(3))
        K = order(mul(a, b))
        if K < 4 or K % 2 or b == c: continue
        rho, x, rot = mul(b, c), tuple(range(n)), []
        for _ in range(order(rho)): rot.append(x); x = mul(x, rho)
        rot = set(rot); D = rot | {mul(b, x) for x in rot}
        aba = mul(mul(a, b), a)
        if a in D or aba not in D or aba in rot: continue
        right = cayley([a, b, c], 3000)
        if right is None: continue
        N = len(right[0]); key = (K, N, order(rho), order(mul(a, c)), order(mul(mul(a, b), mul(a, c))))
        if key in seen: continue
        seen.add(key)
        line, n_lines = blocks(right, [1, 2], N); face, _ = blocks(right, [0, 1], N)
        reached, switched = {line[0]}, set()     # random spanning tree, grown from one line
        ends = [(x, right[0][x]) for x in range(N) if line[x] == line[0]]
        while len(reached) < n_lines:
            i = rng.randrange(len(ends)); ends[i], ends[-1] = ends[-1], ends[i]; x, y = ends.pop()
            if line[y] in reached: continue
            reached.add(line[y]); switched.add(face[x])
            ends += [(z, right[0][z]) for z in range(N) if line[z] == line[y]]
        seen_v, cycles = bytearray(N), 0
        for s in range(N):
            if not seen_v[s]:
                cycles += 1; x = s
                while not seen_v[x]:
                    seen_v[x] = 1; x = right[0 if face[x] in switched else 1][x]
                    seen_v[x] = 1; x = right[2][x]
        if K & (K - 1) == 0:
            assert cycles == 1, (key, cycles)
            count["power of 2, one cycle"] += 1; orders[K] += 1; largest = max(largest, N)
        else: count["other order, %s" % ("one cycle" if cycles == 1 else "more cycles")] += 1
    print(dict(count), "orders of ab:", dict(orders), "largest group:", largest)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1, float(sys.argv[2]) if len(sys.argv) > 2 else 60)
