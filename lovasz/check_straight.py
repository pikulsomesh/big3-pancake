#!/usr/bin/env python3
"""Examples for STRAIGHT.md.

Each example is a group given by generators. The script checks the hypotheses of the theorem by
looking at the whole group, then carries out the construction of sections 1 and 2: the links of one
point are left out, the hexagons on this point get their fixed state, and the other hexagons are
switched until one circle is left. The circle is then walked as a closed walk in the Cayley graph, and
it is checked that it visits every element exactly once.

For the groups PGL(2,53) and PSL(2,53) only the hypotheses are checked. In the examples of Theorem 4 (c),
Theorem 9 (b) and Theorem 10 (b) no links are left out. The graphs for Theorem 9 are given by a group and generators t, y
as at the end of section 6. For them the script also counts the 6-cycles on a vertex, and it gives an
upper bound for the number of automorphisms that fix a vertex. In the examples of Theorem 11 the switch
goes along a closed walk of the graph, as in the last part of section 6.

usage: python3 check_straight.py            the examples of section 7 (about four minutes)
       python3 check_straight.py 4 5        only those of Theorems 4 and 5; 0 is the last group
       python3 check_straight.py random N   N random groups of permutations of each kind
"""
import random
import sys

STATES = {'A': (1, 0, 3, 2, 5, 4), 'B': (5, 2, 1, 4, 3, 0), 'O': (3, 4, 5, 0, 1, 2)}
# the edges of a hexagon in the states A and B, and on a closed walk that goes from 0 to 1 (Theorem 11)
EDGES = {'A': ((0, 1), (2, 3), (4, 5)), 'B': ((1, 2), (3, 4), (5, 0)),
         'P': ((5, 0), (0, 1), (1, 2), (3, 4)), 'Q': ((2, 3), (4, 5))}


# --- two kinds of elements: permutations, and 2 x 2 matrices over Z/p up to scalars -------------------
def perm_mul(x, y):
    return tuple(y[i] for i in x)


def mat_mul(p):
    def norm(m):
        u = next(x for x in m if x)
        i = pow(u, -1, p)
        return tuple(x * i % p for x in m)

    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return norm(((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p))
    return mul, norm


def sl_mul(p):
    """2 x 2 matrices over Z/p, not up to scalars."""
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p)
    return mul


def line32(a, b, c, d):
    """A 2 x 2 matrix over the field with 32 elements, as a permutation of the 33 points z = 0, ..., 31, infinity
    of the projective line. The elements of the field are polynomials over Z/2 modulo t^5 + t^2 + 1, written in
    binary, so 2 is t."""
    def times(x, y):
        r = 0
        for i in range(5):
            r = (r << 1) ^ (37 if r & 16 else 0) ^ (x if y >> (4 - i) & 1 else 0)
        return r
    inv = {x: y for x in range(32) for y in range(32) if times(x, y) == 1}
    res = []
    for x, y in [(z, 1) for z in range(32)] + [(1, 0)]:          # row vectors, multiplied from the right
        u, v = times(x, a) ^ times(y, c), times(x, b) ^ times(y, d)
        res.append(times(u, inv[v]) if v else 32)
    return tuple(res)


def group(gens, mul, one, limit=10 ** 6):
    """All elements, and for every generator the table of right multiplication."""
    idx, els, tab = {one: 0}, [one], [[] for _ in gens]
    i = 0
    while i < len(els):
        for k, g in enumerate(gens):
            y = mul(els[i], g)
            if y not in idx:
                if len(els) >= limit:
                    return None
                idx[y] = len(els)
                els.append(y)
            tab[k].append(idx[y])
        i += 1
    return tab


def order(t):
    """Order of the element whose table is t."""
    n, x = 1, t[0]
    while x:
        x, n = t[x], n + 1
    return n


# --- the kinds of hexagon systems ---------------------------------------------------------------------
def parity(tab, vals):
    """The homomorphism to Z/2 with these values on the generators, or None."""
    par, todo = {0: 0}, [0]
    while todo:
        x = todo.pop()
        for t, v in zip(tab, vals):
            if t[x] not in par:
                par[t[x]] = par[x] ^ v
                todo.append(t[x])
    return par if all(par[t[x]] == par[x] ^ v for t, v in zip(tab, vals) for x in par) else None


class System:
    """Vertices, hexagons (lists of six vertices in cyclic order), links, and the element of each vertex."""

    def __init__(self, kind, tab):
        N = len(tab[0])
        self.kind, self.size, self.tab = kind, N, tab

        def around(x):
            """The hexagon through x."""
            c, z, h = x // N, x % N, []
            for k in range(6):
                h.append(z + c * N)
                z = step[c][k % 2][z]
            assert z == x % N
            return h
        if kind == 'three':                       # a, b, c; hexagons alternate a and b, links are c
            a, b, c = tab
            step, self.link, self.el = [[a, b]], list(c), list(range(N))
        elif kind == 'six':                       # a, x; hexagons are cosets of <x>, links are a
            a, x = tab
            step, self.link, self.el = [[x, x]], list(a), list(range(N))
        elif kind == 'coset':
            # t of order 4, y an involution, s = t^2, and x = sy has order 6. The vertices are the cosets
            # g<s>. The link of g<s> goes to gt<s>, the hexagon is g<s>, gx<s>, gx^2<s>, ...
            t, y = tab
            num, first = [None] * N, []
            for g in range(N):
                if num[g] is None:
                    num[g] = num[t[t[g]]] = len(first)
                    first.append(g)
            self.size = len(first)
            self.link, self.el = [num[t[g]] for g in first], list(range(len(first)))

            def around(x):
                z, h = first[x], []
                for k in range(6):
                    h.append(num[z])
                    z = y[t[t[z]]]
                assert z == first[x]
                return h
        elif kind in ('even', 'evenin', 'braid'):
            # a, b and a subgroup K of index two without b; links go from x in K to xb.
            # even: |a| = 6, a not in K. evenin: |a| = 6, a in K. braid: (ab)^3 = 1, a not in K;
            # the hexagons are x, xa, xab, ..., for x in K
            a, b = tab
            self.out = parity(tab, (0 if kind == 'evenin' else 1, 1))
            assert self.out is not None
            step, back = [[a, b] if kind == 'braid' else [a, a]], [0] * N
            for x in range(N):
                back[b[x]] = x
            self.link = [back[x] if self.out[x] else b[x] for x in range(N)]
            self.el = list(range(N))
        elif kind == 'product':
            # a, b with (ab)^3 = 1; the hexagons are x, xa, xab, ... Two copies of every element: the
            # first is on the hexagon with xa and xb^-1, the second on the one with xa^-1 and xb
            def around(x):
                z, h = x, []
                for k in range(6):
                    h.append(z + k % 2 * N)
                    z = tab[k % 2][z]
                assert z == x
                return h
            self.link = [i + N for i in range(N)] + list(range(N))
            self.el = list(range(N)) * 2
        else:                                     # a, b of order 6; two copies, links join them
            a, b = tab
            step = [[a, a], [b, b]]
            self.link = [i + N for i in range(N)] + list(range(N))
            self.el = list(range(N)) * 2
        V = len(self.link)
        self.hex, self.at = [], [None] * V
        for x in range(V):
            if self.at[x] is None and not (kind == 'braid' and self.out[x]):
                h = around(x)
                assert len(set(h)) == 6
                for k, z in enumerate(h):
                    self.at[z] = (len(self.hex), k)
                self.hex.append(h)
        # points: circles of links and diagonals
        self.point, self.n = [None] * V, None
        k = 0
        for x in range(V):
            if self.point[x] is None:
                y = x
                while self.point[y] is None:
                    self.point[y] = k
                    y = self.link[y]
                    self.point[y] = k
                    y = self.opp(y)
                k += 1
        self.points = k
        # the graph of hexagons and links
        seen, todo = {0}, [0]
        while todo:
            x = todo.pop()
            for y in self.hex[self.at[x][0]] + [self.link[x]]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        self.connected = len(seen) == V

    def neighbours(self):
        """The neighbours of every vertex in the graph with the hexagons and the links."""
        nb = [[y] for y in self.link]
        for h in self.hex:
            for i in range(6):
                nb[h[i]] += [h[i - 1], h[(i + 1) % 6]]
        return nb

    def stabiliser_bound(self):
        """An upper bound for the number of automorphisms of this graph that fix a vertex. Fix vertices
        one after another, until colour refinement separates all vertices. Each of them has at most as
        many images as there are vertices of its colour."""
        nb = self.neighbours()
        col, bound = [0] * len(nb), 1
        col[0] = 1
        while True:
            k = 0
            while len(set(col)) > k:
                k = len(set(col))
                key = [(col[x], *sorted(col[y] for y in nb[x])) for x in range(len(nb))]
                names = {c: i for i, c in enumerate(sorted(set(key)))}
                col = [names[c] for c in key]
            if k == len(nb):
                return bound
            cells = {}
            for x, c in enumerate(col):
                cells.setdefault(c, []).append(x)
            c = min((c for c in cells.values() if len(c) > 1), key=len)
            bound *= len(c)
            col[c[0]] = k

    def six_cycles(self):
        """The number of 6-cycles through the first vertex."""
        nb, walks = self.neighbours(), [[0]]
        for k in range(5):
            walks = [w + [y] for w in walks for y in nb[w[-1]] if y not in w]
        return sum(w[-1] in nb[0] for w in walks) // 2

    def opp(self, y):
        h, i = self.at[y]
        return self.hex[h][(i + 3) % 6]

    def bipartite(self):
        col, todo = {0: 0}, [0]
        nb = self.neighbours() if self.kind == 'coset' else list(zip(*self.tab))
        while todo:
            x = todo.pop()
            for y in nb[x]:
                if y not in col:
                    col[y] = 1 - col[x]
                    todo.append(y)
                elif col[y] == col[x]:
                    return False
        return True

    def no_sign(self):
        """Theorem 4 (c): no homomorphism from K to Z/2 sends both a and bab^-1 to 1."""
        a, b = self.tab
        c = [self.link[a[b[x]]] if not self.out[x] else None for x in range(self.size)]
        return parity([a, c], (1, 1)) is None

    def h1(self, share=False):
        """Three different points on every hexagon, and no two points on two common hexagons, unless
        share is true. Returns the number n of hexagons on a point, or None."""
        seen, cnt = set(), {}
        for h in self.hex:
            P = sorted(self.point[h[i]] for i in range(3))
            if len(set(P)) < 3:
                return None
            for e in ((P[0], P[1]), (P[0], P[2]), (P[1], P[2])):
                if e in seen and not share:
                    return None
                seen.add(e)
            for x in P:
                cnt[x] = cnt.get(x, 0) + 1
        assert len(set(cnt.values())) == 1
        return cnt[0]

    def chain(self, word):
        """Theorem 11: the hexagons on the closed walk 1, x, xy, xyx, ... for the word xy. The letters A
        and B are the inverses of a and b. Every hexagon is listed from the vertex where the walk enters it
        in the direction of the walk."""
        x, res = 0, []
        while x or not res or len(res) % 2:
            c = word[len(res) % 2]
            h, i = self.at[x + self.size * (c in 'Ab')]
            e = self.hex[h][i:] + self.hex[h][:i]
            res.append((h, e if c in 'ab' else e[:1] + e[:0:-1]))
            x = self.el[res[-1][1][1]]
        return res

    def chain_apart(self, word):
        """The points of the walk, and the third points of every second hexagon, are different."""
        walk = self.chain(word)
        P = [self.point[e[0]] for h, e in walk] + [self.point[e[2]] for h, e in walk[1::2]]
        return len(set(P)) == len(P)

    def short(self, mate, out, free):
        """The free hexagons on all circles but the longest one."""
        seen, circ = [False] * len(mate), []
        for x in range(len(mate)):
            if not seen[x] and not out[x]:
                c = []
                while not seen[x]:
                    seen[x] = True
                    c.append(x)
                    x = self.link[x]
                    seen[x] = True
                    x = mate[x]
                circ.append(c)
        circ.sort(key=len)
        return [h for c in circ[:-1] for h in {self.at[x][0] for x in c} if h in free]

    # --- the construction -----------------------------------------------------------------------------
    def cycle(self, rng, explode=True, chain=None):
        """A Hamilton cycle of the Cayley graph as a list of elements, by the construction."""
        V, out = len(self.link), [False] * len(self.link)
        state = ['O'] * len(self.hex)
        mate = [self.opp(x) for x in range(V)]
        if explode:
            for x in range(V):
                out[x] = self.point[x] == self.point[0]
            second, y, s = set(), 0, 0            # every other hexagon around the point
            while self.kind in ('sixsix', 'product') and (y or not s):
                if s % 2:
                    second.add(self.at[y][0])
                y, s = self.link[self.opp(y)], s + 1
            for h, e in enumerate(self.hex):
                i = next((i for i in range(6) if out[e[i]]), None)
                if i is None:
                    continue
                e = e[i:] + e[:i]
                two = h in second
                state[h] = 'F' if two else 'E'
                for x, y in ((1, 2), (4, 5)) if two else ((1, 5), (2, 4)):
                    mate[e[x]], mate[e[y]] = e[y], e[x]
        turned = {}
        for k, (h, e) in enumerate(self.chain(chain) if chain else []):
            state[h], turned[h] = 'PQ'[k % 2], e
            for x, y in ((2, 3), (4, 5)) if k % 2 else ((2, 5), (3, 4)):
                mate[e[x]], mate[e[y]] = e[y], e[x]
            out[e[0]] = out[e[1]] = True
        free = [h for h, s in enumerate(state) if s == 'O']

        def put(h, s):
            state[h] = s
            for i, j in enumerate(STATES[s]):
                mate[self.hex[h][i]] = self.hex[h][j]

        def outside(h):
            """Which ends of h are joined outside h."""
            r, e = {}, self.hex[h]
            for i in range(6):
                if i not in r:
                    y = self.link[e[i]]
                    while self.at[y][0] != h:
                        y = self.link[mate[y]]
                    j = self.at[y][1]
                    r[i], r[j] = j, i
            return r

        def circles(r, s):
            n, seen = 0, set()
            for i in range(6):
                if i not in seen:
                    n += 1
                    while i not in seen:
                        seen.add(i)
                        i = r[i]
                        seen.add(i)
                        i = STATES[s][i]
            return n

        # a forest: hexagons that join three different components
        root = list(range(self.points))

        def find(x):
            while root[x] != x:
                root[x] = root[root[x]]
                x = root[x]
            return x
        comp = self.points - (1 if explode else 0)
        for h, s in enumerate(state):
            if s in 'EF':
                i = next(i for i in range(6) if out[self.hex[h][i]])
                x, y = (find(self.point[self.hex[h][(i + k) % 6]]) for k in (1, 2))
                root[x] = y
                comp -= 1
            if s in 'PQ':
                for i in (1, 2) if s == 'Q' else (1,):
                    x, y = (find(self.point[turned[h][k]]) for k in (0, i))
                    root[x] = y
                    comp -= x != y
        order_ = free[:]
        rng.shuffle(order_)
        for h in order_:
            R = {find(self.point[self.hex[h][i]]) for i in range(3)}
            if len(R) == 3:
                x, y, z = R
                root[x] = root[y] = z
                comp -= 2
                put(h, 'A')
        start = comp
        # switch single hexagons as long as the number of circles does not grow
        steps, near = 0, []
        while comp > 1:
            steps += 1
            if steps > 200000:
                return None
            if chain and (steps % 50 == 1 or not near):   # faster: most switches at circles that are not the longest
                near = self.short(mate, out, set(free))
            h = rng.choice(near if near and rng.random() < 0.9 else free)
            r = outside(h)
            old = circles(r, state[h])
            s = rng.choice([s for s in 'ABO' if s != state[h]])
            new = circles(r, s)
            if new <= old:
                put(h, s)
                comp += new - old
                near = near if new == old else []
        # Lemma 2: replace the diagonals one at a time
        for h in free:
            if state[h] == 'O':
                r = outside(h)
                put(h, next(s for s in 'AB' if circles(r, s) == 1))
        self.info = (start, steps)
        # the closed walk
        if chain:
            nb = [[] for _ in range(self.size)]
            for h, s in enumerate(state):
                e = [self.el[x] for x in turned.get(h, self.hex[h])]
                for i, j in EDGES[s]:
                    nb[e[i]].append(e[j])
                    nb[e[j]].append(e[i])
            assert all(len(y) == 2 for y in nb)
            w = [0, nb[0][0]]
            while w[-1]:
                y = nb[w[-1]]
                w.append(y[0] if y[0] != w[-2] else y[1])
            return w[:-1]
        w, x = [], next(x for x in range(V) if not out[x])
        first = x
        while True:
            w.append(self.el[x])
            h, i = self.at[x]
            y = mate[x]
            j = self.at[y][1]
            if state[h] == 'E':
                w.append(self.el[self.hex[h][(i + 1) % 6 if (j - i) % 6 == 2 else (i - 1) % 6]])
            w.append(self.el[y])
            x = self.link[y]
            if x == first:
                break
        if self.kind in ('sixsix', 'product'):    # contract the links
            w = [g for i, g in enumerate(w) if g != w[i - 1]]
        return w

    def is_hamilton(self, w):
        nb = [set(y) for y in (self.neighbours() if self.kind == 'coset' else zip(*self.tab))]
        ok = all(w[i] in nb[w[i - 1]] or w[i - 1] in nb[w[i]] for i in range(len(w)))
        return ok and len(w) == self.size and len(set(w)) == self.size


def word(tab, *ks):
    """Table of the product of the generators ks."""
    t = list(range(len(tab[0])))
    for k in ks:
        t = [tab[k][x] for x in t]
    return t


def describe(kind, tab):
    if kind == 'three':
        return '|ac| = %d, |bc| = %d, |abac| = %d' % (order(word(tab, 0, 2)), order(word(tab, 1, 2)), order(word(tab, 0, 1, 0, 2)))
    if kind == 'six':
        return '|ax| = %d, |ax^3| = %d' % (order(word(tab, 0, 1)), order(word(tab, 0, 1, 1, 1)))
    if kind in ('even', 'evenin'):
        return '|a| = %d, |b| = %d, |ab| = %d, a %s K' % (order(tab[0]), order(tab[1]), order(word(tab, 0, 1)), 'not in' if kind == 'even' else 'in')
    if kind == 'coset':
        return '|t| = %d, |y| = %d, |t^2y| = %d, |ty| = %d' % (order(tab[0]), order(tab[1]), order(word(tab, 0, 0, 1)), order(word(tab, 0, 1)))
    if kind == 'braid':
        return '|a| = %d, |b| = %d, |ab| = %d' % (order(tab[0]), order(tab[1]), order(word(tab, 0, 1)))
    if kind == 'product':
        return '|a| = %d, |b| = %d, |aba| = %d' % (order(tab[0]), order(tab[1]), order(word(tab, 0, 1, 0)))
    return '|ab| = %d, |a^3b^3| = %d' % (order(word(tab, 0, 1)), order(word(tab, 0, 0, 0, 1, 1, 1)))


def run(name, kind, gens, mul, one, build=True, small=False, older=False, odd=False, chain=None):
    """small: a group in which n is odd and too small, so that the theorem says nothing about it.
    older: an example of Theorem 4 (c), with a condition on K only.
    odd: an example of Theorem 9 (b) or 10 (b), with an odd number of points and any n.
    chain: an example of Theorem 11, with this word of two letters."""
    tab = group(gens, mul, one)
    S = System(kind, tab)
    if chain:
        n, c, ok = S.h1(), len(S.chain(chain)) // 2, S.connected and S.points % 2 == 0 and S.chain_apart(chain)
        ok = ok and n is not None and n % 2 == 1 and c % 2 == 0 and (n >= 12 * c) != small
        line = '%s, order %d: %s, |%s| = %d; n = %s, %d points, %sbipartite' % (name, S.size, describe(kind, tab),
            {'aa': 'a^2', 'aB': 'ab^-1', 'bb': 'b^2'}[chain], c, n, S.points, '' if S.bipartite() else 'not ')
        line += '; HYPOTHESES FAIL' if not ok else '; n is too small for the theorem' if small else '; hypotheses hold'
        if build and ok:
            w = S.cycle(random.Random(1), False, chain)
            ok = w is not None and S.is_hamilton(w)
            line += '; cycle %s (%d components after the first pass, %d steps)' % ('found and walked' if ok else 'NOT FOUND', *S.info)
        print(line, flush=True)
        return ok
    if kind == 'coset':
        name += ', order %d; graph' % len(tab[0])
    if older:
        ok = S.connected and S.no_sign()
        line = '%s, order %d: %s; %s' % (name, S.size, describe(kind, tab), 'hypothesis of (c) holds' if ok else 'HYPOTHESIS FAILS')
        if ok:
            w = S.cycle(random.Random(1), False)
            ok = w is not None and S.is_hamilton(w)
            line += '; cycle %s' % ('found and walked' if ok else 'NOT FOUND')
        print(line, flush=True)
        return ok
    n, bip = S.h1(odd), S.bipartite()
    line = '%s, order %d: %s; n = %s, %d points, %sbipartite' % (name, S.size, describe(kind, tab), n, S.points, '' if bip else 'not ')
    ok = S.connected and n is not None and (S.points % 2 == 1 if odd else S.points % 2 == 0 and ((n >= 6 and n % 2 == 0) or (n >= 27 and kind != 'product') or small))
    if kind == 'coset':
        c = S.six_cycles()
        ok &= c == 1
        line += '; 6-cycles on a vertex: %d; at most %d automorphisms fix a vertex' % (c, S.stabiliser_bound())
    line += '; n is too small for the theorem' if small else '; hypotheses hold' if ok else '; HYPOTHESES FAIL'
    if build and ok:
        w = S.cycle(random.Random(1), not odd)
        good = w is not None and S.is_hamilton(w)
        line += '; cycle %s (%d components after the first pass, %d steps)' % ('found and walked' if good else 'NOT FOUND', *S.info)
        ok = good
    print(line, flush=True)
    return ok


def rand_cycles(rng, m, orders):
    """A random permutation of m points whose cycle lengths are drawn from orders."""
    while True:
        q, r, i = list(range(m)), list(range(m)), 0
        rng.shuffle(q)
        while i < m:
            k = rng.choice([k for k in orders if i + k <= m])
            for j in range(k):
                r[q[i + j]] = q[i + (j + 1) % k]
            i += k
        return tuple(r)


def perm_order(x):
    n, y, e = 1, x, tuple(range(len(x)))
    while y != e:
        y, n = perm_mul(y, x), n + 1
    return n


def random_gens(rng, kind):
    while True:
        m = rng.randrange(6, 12)
        if kind == 'product':                     # a has any order, and ab has order 3
            a = rand_cycles(rng, m, list(range(1, 9)))
            b = perm_mul(tuple(sorted(range(m), key=lambda i: a[i])), rand_cycles(rng, m, [1, 3]))
            if perm_order(perm_mul(a, b)) == 3 and perm_order(a) > 2 and perm_order(b) > 2:
                return a, b
            continue
        if kind in ('even', 'evenin', 'braid'):
            a, b = rand_cycles(rng, m, [1, 2, 3, 6] if kind != 'braid' else list(range(1, 9))), rand_cycles(rng, m, list(range(1, 9)))
            if kind == 'braid':                   # make ab an element of order 3
                b = perm_mul(tuple(sorted(range(m), key=lambda i: a[i])), rand_cycles(rng, m, [1, 3]))
            if perm_order(b) % 2 == 0 and perm_order(b) > 2 and (perm_order(perm_mul(a, b)) == 3 if kind == 'braid' else perm_order(a) == 6):
                return a, b
            continue
        if kind == 'three':
            a, b, c = (rand_cycles(rng, m, [1, 2]) for _ in range(3))
            if perm_order(perm_mul(a, b)) == 3 and {perm_order(a), perm_order(b), perm_order(c)} == {2} and c not in (a, b):
                return a, b, c
        else:
            a, b = rand_cycles(rng, m, [1, 2] if kind == 'six' else [1, 2, 3, 6]), rand_cycles(rng, m, [1, 2, 3, 6])
            if perm_order(b) == 6 and perm_order(a) == (2 if kind == 'six' else 6):
                return a, b


def random_main(count):
    rng, good = random.Random(2), True
    for kind in ('three', 'six', 'sixsix', 'even', 'evenin', 'braid', 'product', 'odd'):
        seen = done = 0
        while done < count:
            gens = random_gens(rng, 'product' if kind == 'odd' else kind)
            tab = group(gens, perm_mul, tuple(range(len(gens[0]))), 3000)
            if tab is None:
                continue
            try:
                S = System('product' if kind == 'odd' else kind, tab)
            except AssertionError:
                continue
            n = S.h1()
            seen += 1
            if kind == 'odd':                     # as in Theorem 11, but n may be too small for it
                if S.connected and n is not None and n % 2 and S.points % 2 == 0:
                    words = [x for x in ('aa', 'aB', 'bb') if len(S.chain(x)) % 4 == 0 and S.chain_apart(x)]
                    if words:
                        done += 1
                        w = S.cycle(rng, False, words[0])
                        ok = w is not None and S.is_hamilton(w)
                        good &= ok
                        print('odd: order %d, %s, walk of length %d, n = %d: %s' % (S.size, describe('product', tab), len(S.chain(words[0])), n, 'cycle walked' if ok else 'NO CYCLE FOUND'), flush=True)
                continue
            if not S.connected or n is None or S.points % 2 or not ((n >= 6 and n % 2 == 0) or (n >= 27 and kind != 'product')):
                continue
            done += 1
            w = S.cycle(rng)
            ok = w is not None and S.is_hamilton(w)
            good &= ok
            print('%s: order %d, %s, n = %d, %sbipartite: %s' % (kind, S.size, describe(kind, tab), n, '' if S.bipartite() else 'not ', 'cycle walked' if ok else 'NO CYCLE FOUND'), flush=True)
        print('%s: %d groups with the hypotheses among %d' % (kind, done, seen), flush=True)
    return good


def perm(m, cycles):
    """The permutation of 0, ..., m - 1 with the given cycles."""
    r = list(range(m))
    for c in cycles.split():
        c = [int(k) for k in c]
        for i, k in enumerate(c):
            r[k] = c[(i + 1) % len(c)]
    return tuple(r)


def examples(which):
    def pgl(p, kind, gens, build=True, small=False, name='PGL(2,%d)'):
        mul, norm = mat_mul(p)
        return run(name % p, kind, [norm(x) for x in gens], mul, (1, 0, 0, 1), build, small)

    def sym(m, kind, *gens, name='S_%d', older=False):
        m = m + 2 if 'Z' in name else m
        return run(name % (m - 2 if 'Z' in name else m), kind, [perm(m, x) for x in gens], perm_mul, tuple(range(m)), older=older)

    ok = True
    if 1 in which:
        print('Theorem 1: a, b, c')
        ok &= pgl(11, 'three', [(1, 0, 6, 10), (1, 5, 0, 10), (1, 4, 6, 10)])
        ok &= pgl(19, 'three', [(1, 16, 17, 18), (1, 12, 13, 18), (1, 16, 1, 18)])
        ok &= pgl(53, 'three', [(1, 25, 5, 52), (1, 21, 20, 52), (1, 32, 31, 52)], False)
    if 2 in which:
        print('Theorem 2 (a): a, x')
        ok &= sym(7, 'six', '03 14 26', '046 15')
        ok &= sym(8, 'six', '07 25 46', '053 14 267')
        ok &= pgl(53, 'six', [(1, 5, 30, 52), (1, 50, 27, 6)], False)
    if 3 in which:
        print('Theorem 3 (a): a, b')
        ok &= sym(6, 'sixsix', '013 25', '041523')
        ok &= sym(7, 'sixsix', '061 45', '014236')
        ok &= sym(7, 'sixsix', '023541', '031546')
    if 4 in which:
        print('Theorem 4 (i), (a): a, b; K has the even permutations, or the matrices whose determinant is a square')
        ok &= sym(7, 'even', '15 364', '03145 26')
        ok &= sym(7, 'even', '016453', '061 2534')
        ok &= sym(8, 'even', '142537', '02351647')
        ok &= pgl(53, 'even', [(1, 43, 27, 28), (1, 19, 6, 40)], False)
        print('Theorem 4 (ii), (a): a, b; Z/2 permutes two more symbols; K = S_m')
        ok &= sym(6, 'evenin', '042 15', '04523 67', name='S_%d x Z/2')
        ok &= sym(7, 'evenin', '153426', '0412653 78', name='S_%d x Z/2')
        ok &= sym(7, 'evenin', '143562', '012 3546 78', name='S_%d x Z/2')
        ok &= sym(7, 'evenin', '034621', '01534 78', name='S_%d x Z/2')
        print('Theorem 4 (ii), (c): a, b; K has the even permutations')
        ok &= sym(7, 'evenin', '054 16 23', '03214 56', older=True)
        ok &= sym(7, 'evenin', '045 13 26', '0426 135', older=True)
    if 5 in which:
        print('Theorem 5 (a): a, b')
        ok &= sym(7, 'braid', '06 14235', '04316 25')
        ok &= sym(7, 'braid', '045126', '0163 254')
        ok &= pgl(53, 'braid', [(1, 32, 48, 33), (1, 35, 12, 47)], False)
    if 9 in which:
        print('Theorem 9 (a), (b): t, y. In (b) t and y are (0 1 2 3) and (0 4) on five symbols, and z -> -z and z -> 1 - z modulo 25')
        ok &= sym(7, 'coset', '0213 56 78', '06 13 24 78', name='S_%d x Z/2')
        t, y = ([5 + (c - z) % 25 for z in range(25)] for c in (0, 1))
        ok &= run('S_5 and D_25 with the same sign', 'coset', [(1, 2, 3, 0, 4, *t), (4, 1, 2, 3, 0, *y)], perm_mul, tuple(range(30)), odd=True)
    if 10 in which:
        print('Theorem 10 (a), (b): a, b. In (b) a and b are z -> 2z + 1 and z -> 13z modulo 37')
        ok &= sym(7, 'product', '05 1463', '05324', name='A_%d')
        ok &= sym(7, 'product', '0514263', '0341562', name='A_%d')
        ok &= run('M_11', 'product', [(3, 2, 9, 10, 0, 4, 6, 1, 7, 8, 5), (3, 7, 4, 6, 10, 8, 2, 5, 9, 0, 1)], perm_mul, tuple(range(11)))
        ok &= pgl(19, 'product', [(1, 2, 15, 17), (1, 11, 14, 13)], name='PSL(2,%d)')
        ok &= pgl(53, 'product', [(1, 46, 30, 9), (1, 3, 6, 42)], False, name='PSL(2,%d)')
        ok &= run('AGL(1,37)', 'product', [tuple((2 * z + 1) % 37 for z in range(37)), tuple(13 * z % 37 for z in range(37))], perm_mul, tuple(range(37)), odd=True)
    if 11 in which:
        print('Theorem 11 (a), (b): a, b; n is odd')
        ok &= run('SL(2,32)', 'product', [line32(2, 1, 1, 0), line32(18, 1, 1, 0)], perm_mul, tuple(range(33)), chain='aB')
        ok &= run('PSL(2,53)', 'product', [(1, 46, 33, 33), (1, 17, 38, 50)], mat_mul(53)[0], (1, 0, 0, 1), False, chain='aB')
        ok &= run('PSL(2,73)', 'product', [(1, 29, 24, 40), (1, 18, 5, 42)], mat_mul(73)[0], (1, 0, 0, 1), False, chain='aa')
        ok &= run('SL(2,71)', 'product', [(12, 1, 70, 0), (70, 1, 12, 58)], sl_mul(71), (1, 0, 0, 1), False, chain='aa')
    if 0 in which:
        print('Outside the theorems: n odd and small')
        ok &= pgl(13, 'three', [(1, 5, 8, 12), (0, 1, 5, 0), (1, 9, 5, 12)], small=True)
        ok &= pgl(17, 'six', [(1, 6, 16, 16), (1, 4, 13, 6)], small=True)
        ok &= run('PSL(2,17)', 'product', [(1, 0, 4, 8), (1, 10, 2, 4)], mat_mul(17)[0], (1, 0, 0, 1), small=True, chain='aa')
    return ok


if __name__ == '__main__':
    if sys.argv[1:2] == ['random']:
        sys.exit(0 if random_main(int(sys.argv[2])) else 1)
    sys.exit(0 if examples([int(k) for k in sys.argv[1:]] or [1, 2, 3, 4, 5, 9, 10, 11, 0]) else 1)
