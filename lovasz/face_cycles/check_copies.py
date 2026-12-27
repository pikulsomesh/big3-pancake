"""All cycles left by a face joined at once: g copies of one hexagon.

Reads lines like those of strict.txt (three permutations a, b, c and n; the group is generated in Sym x Dih_n by
(a,s), (b,s), (c,s')).  Switches the face <a,c>, then g (or g - 1 for even g) copies k^i H of one untouched hexagon
H = {s,x,x'} with x, x' off the face, and counts cycles.  For odd g it also looks for a forest of unblocked triples
and walks the final cycle.   usage: check_copies.py FILE
"""
import random, re, sys
from math import gcd

def run(line, rnd):
    n = int(re.search(r' n=(\d+)', line)[1])
    P = [tuple(map(int, p.split())) for p in line.split(':')[1].split('/')[:3]]
    gens = [(P[0], 0, 1), (P[1], 0, 1), (P[2], 1, 1)]
    def mul(x, y):
        return (tuple(x[0][i] for i in y[0]), (x[1] - y[1] if x[2] else x[1] + y[1]) % n, x[2] ^ y[2])
    e = (tuple(range(len(P[0]))), 0, 0); num = {e: 0}; el = [e]
    for x in el:
        for g in gens:
            y = mul(x, g)
            if y not in num: num[y] = len(el); el.append(y)
    N = len(el); A, B, C = ([num[mul(x, g)] for x in el] for g in gens)
    def lab(alt):                                   # cycles of b-partner / alt
        l = [-1] * N; k = 0
        for i in range(N):
            if l[i] < 0:
                x = i
                while l[x] < 0: l[x] = k; x = nb[x]; l[x] = k; x = alt[x]
                k += 1
        return l, k
    nb = B[:]
    pt, v = lab(C)
    E = []; x = 0
    while True:
        E += [x, A[x]]; x = C[A[x]]
        if x == 0: break
    Eset = set(E); alt = [A[x] if x in Eset else C[x] for x in range(N)]
    S = {pt[x] for x in E}
    cy, k0 = lab(alt); g = k0 - (v - len(S))
    # K = <bc> n <ac>; its generator that moves every point by the shortest rotation
    y = mul(gens[1], gens[2]); t = mul(gens[0], gens[2])
    T = set(); z = e
    while z not in T: T.add(z); z = mul(z, t)
    z = y
    while z not in T: z = mul(z, y)
    hexa = lambda h: [h, B[h], A[B[h]], B[A[B[h]]], A[B[A[B[h]]]], B[A[B[A[B[h]]]]]]
    def free(h):                                    # x, x' off the face, h on it
        H = hexa(h); q = {pt[u] for u in H}
        return pt[h] in S and len(q & S) == 1
    def switch(h):                                  # b-edges of the hexagon become its a-edges
        H = hexa(h)
        for u in H: assert nb[u] == B[u] and alt[u] != A[u]
        for u in H: nb[u] = A[u]
    h0 = rnd.choice([h for h in range(N) if free(h)])
    m = g if g % 2 else g - 1
    h = el[h0]; used = {h0}
    for i in range(m):
        switch(num[h]); h = mul(z, h)
    cy, k1 = lab(alt)
    ok = k1 == k0 - (m + 1)                         # m face cycles and C(x), C(x') become one
    if g % 2 == 0 or (v - len(S)) % 2: return N, v, len(S), g, ok, None
    # forest for the rest: random greedy with restarts, by true cycle counts
    trip = {}
    for h in range(N):
        q = frozenset(pt[u] for u in hexa(h))
        if len(q & S) <= 1: trip.setdefault(q, h)
    keys = list(trip); first = frozenset(pt[u] for u in hexa(h0))
    for _ in range(20000):
        par = list(range(v))
        def f(x):
            while par[x] != x: x = par[x]
            return x
        s0 = min(S)
        for s in S | first: par[f(s)] = f(s0)
        rnd.shuffle(keys); F = []
        for q in keys:
            r = {f(u) for u in q}
            if len(r) == 3:
                r = list(r); par[r[0]] = par[r[1]] = r[2]; F.append(q)
        if 2 * (len(F) + 1) == v - len(S): break
    else: return N, v, len(S), g, ok, None
    for q in F: switch(trip[q])
    return N, v, len(S), g, ok, lab(alt)[1]

rnd = random.Random(1); tot = bad = ham = 0
for line in open(sys.argv[1]):
    if ':' not in line or '/' not in line: continue
    r = run(line, rnd); tot += 1; bad += not r[4]; ham += r[5] == 1
    print('|G| %d, v %d, face points %d, g %d: copies join %s; cycles at the end %s' % r, flush=True)
print('lines', tot, 'copies fail', bad, 'Hamilton cycles', ham)
