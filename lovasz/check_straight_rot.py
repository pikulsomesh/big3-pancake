#!/usr/bin/env python3
"""Tests for Theorem 2 of STRAIGHT_OVERLAP.md and for STRAIGHT_THREE.md: the overlap K = D & aDa consists of k powers
of abac.

Each example is a group given by three involutions a, b, c with (ab)^3 = 1, as the list of all its elements.
The script finds D = <aba, c>, K, m = |abac|/k, and whether the graph is bipartite. Then it follows the proof.

1. Which case holds: three points (m = 1), a ring of three hexagons (section 5), or separate hexagons
   (section 4). For m = 2 or 3 without a ring also: m separate hexagons, or 9 or 15 points.
2. It switches the hexagons of the proof and follows every circle until it comes back to its first vertex x0 up
   to a power of s (section 5) or of z (section 4). If it comes back to s^e x0, then a function f with
   f(sx) = v f(x) that is constant on the circle is zero, unless v^e = 1. The script checks for every odd order
   that v can have that no circle is left where v^e = 1, for one of the two states in section 5.
3. It searches for a state of the free hexagons of G, or of G/<z^q> if k = 2^i q with q odd, that leaves one circle,
   lifts it to G, turns it into a closed walk and checks that the walk is a Hamilton cycle. The theorems say that such a
   state exists. The search is a random one, so this is a test of the statement and not of the proof.
4. If m = 3 and there is a ring, it checks which of the four relations of STRAIGHT_THREE.md holds in G/K, and that
   the group is as sections 7 and 8 of that page say. Step 3 is done here too, but the page uses other theorems.

usage: python3 check_straight_rot.py                    the examples of the two pages (a few seconds)
       python3 check_straight_rot.py random T S         random groups of order at most 1,500 for T seconds, with the
                                                        seed S, steps 1, 2 and 4
       python3 check_straight_rot.py random T S build   the same with step 3
       python3 check_straight_rot.py random T S three   only groups with m = 3
"""
import random
import sys
import time

from check_straight import group, order, perm_mul, word
from check_straight_overlap import overlap


def left(tab, w):
    """The table of left multiplication by the word w."""
    y = 0
    for i in w:
        y = tab[i][y]
    res, todo = [None] * len(tab[0]), [0]
    res[0] = y
    for x in todo:
        for t in tab:
            if res[t[x]] is None:
                res[t[x]] = t[res[x]]
                todo.append(t[x])
    return res


def bipartite(tab):
    col, todo = [None] * len(tab[0]), [0]
    col[0] = 0
    for x in todo:
        for t in tab:
            if col[t[x]] is None:
                col[t[x]] = 1 - col[x]
                todo.append(t[x])
            elif col[t[x]] == col[x]:
                return None
    return col


class Exploded:
    """The Cayley graph without the links of the point D."""
    def __init__(self, tab, n, m):
        self.tab, self.n, self.m, self.k = tab, n, m, n // m
        a, b, c = tab
        self.N = N = len(a)
        self.aba = word(tab, 0, 1, 0)
        self.s = left(tab, (0, 1, 0, 2))
        self.z = left(tab, (0, 1, 0, 2) * m)
        self.pt, self.points = [None] * N, 0
        for x in range(N):
            if self.pt[x] is None:
                todo = [x]
                self.pt[x] = self.points
                for y in todo:
                    for t in (self.aba, c):
                        if self.pt[t[y]] is None:
                            self.pt[t[y]] = self.points
                            todo.append(t[y])
                self.points += 1
        pt = self.pt
        self.free = [pt[x] and pt[a[x]] and pt[b[x]] for x in range(N)]
        self.R, self.S, x, y = {}, {}, a[0], b[0]
        for j in range(m):
            self.R[pt[x]], self.S[pt[y]] = j, j
            x, y = self.s[x], self.s[y]
        assert len(self.R) == len(self.S) == m and not set(self.R) & set(self.S)

    def hexagon(self, x):
        a, b, _ = self.tab
        h = [x]
        for i in range(5):
            x = (b if i % 2 else a)[x]
            h.append(x)
        return h

    def outer(self, x):
        """The other two points of the hexagon of x."""
        a, b, _ = self.tab
        return self.pt[a[x]], self.pt[b[x]]

    def position(self, side, j, i):
        """The element s^j a s^i or s^j b s^i."""
        x = word(self.tab, *([0, 1, 0, 2] * j + [side] + [0, 1, 0, 2] * i))
        return x[0]

    def ring(self):
        """A free hexagon at the point aD with a point s^j b D, as the position i of a s^i."""
        for i in range(1, self.m):
            x = self.position(0, 0, i)
            assert self.free[x]
            if any(q in self.S for q in self.outer(x)):
                return i
        return None

    def separate(self):
        """One free hexagon for every j at s^j a D or s^j b D, no two with a common point."""
        cand = [[self.position(side, j, i) for side in (0, 1) for i in range(1, self.m)] for j in range(self.m)]
        for l in cand:
            for x in l:
                assert not any(q in self.R or q in self.S or q == 0 for q in self.outer(x))

        def rec(j, used):
            if j == self.m:
                return []
            for x in cand[j]:
                p = set(self.outer(x))
                if not p & used:
                    r = rec(j + 1, used | p)
                    if r is not None:
                        return [x] + r
            return None
        return rec(0, set())

    def state(self, hexes, sym, e):
        """The state e (0 joins x to xa, 1 joins x to xb) on the hexagons and their translates by sym, diagonals elsewhere."""
        st = [2] * self.N
        for x in hexes:
            h = self.hexagon(x)
            while st[h[0]] == 2:
                for y in h:
                    st[y] = e
                h = [sym[y] for y in h]
        return st

    def pair(self, st, x):
        a, b, _ = self.tab
        if self.free[x]:
            return (a[x], b[x], self.aba[x])[st[x]]
        if self.pt[x] == 0:
            return self.aba[x]
        return b[a[x]] if self.pt[a[x]] == 0 else a[b[x]]

    def shifts(self, st, sym):
        """For every circle up to sym: the number e with first return to sym^e x0."""
        c = self.tab[2]
        orb, num = [None] * self.N, [None] * self.N
        for x in range(self.N):
            if orb[x] is None:
                y, i = x, 0
                while orb[y] is None:
                    orb[y], num[y] = x, i
                    y, i = sym[y], i + 1
        seen, res = set(), set()
        for x in range(self.N):
            if orb[x] != x or x in seen or self.pt[x] == 0:
                continue
            y = x
            while True:
                seen.add(orb[y])
                p = self.pair(st, y)
                seen.add(orb[p])
                y = c[p]
                if orb[y] == x:
                    break
            res.add(num[y])
        return res

    def circles(self, st):
        c = self.tab[2]
        cid, k = [None] * self.N, 0
        for x in range(self.N):
            if cid[x] is None and self.pt[x]:
                y = x
                while cid[y] is None:
                    cid[y] = k
                    y = self.pair(st, y)
                    cid[y] = k
                    y = c[y]
                k += 1
        return cid, k

    def search(self, rng, tries=40):
        """A state with one circle, by switching hexagons that meet three circles, and neutral changes."""
        reps, seen = [], set()
        for x in range(self.N):
            if self.free[x] and x not in seen:
                h = self.hexagon(x)
                seen.update(h)
                reps.append(h)
        for _ in range(tries):
            st = [2] * self.N
            cid, k = self.circles(st)
            idle = 0
            while k > 1 and idle < 6 * len(reps):
                h = rng.choice(reps)
                old = st[h[0]]
                new = rng.choice([e for e in range(3) if e != old])
                if old == 2 and len({cid[y] for y in h}) < 3 and rng.random() < .7:
                    idle += 1
                    continue
                for y in h:
                    st[y] = new
                cid2, k2 = self.circles(st)
                if k2 <= k:
                    idle = idle + 1 if k2 == k else 0
                    cid, k = cid2, k2
                else:
                    idle += 1
                    for y in h:
                        st[y] = old
            if k == 1:
                return st
        return None

    def walk(self, st):
        """The closed walk that belongs to a state with one circle. Pairs of hexagons on D go through D."""
        a, b, c = self.tab
        x = next(x for x in range(self.N) if self.pt[x] and self.free[x])
        w, y = [], x
        while True:
            w.append(y)
            p = self.pair(st, y)
            if self.free[y]:
                if st[y] == 2:                       # a diagonal is not an edge
                    return None
            else:
                w.append(a[y] if self.pt[a[y]] == 0 else b[y])
            w.append(p)
            y = c[p]
            if y == x:
                return w


def hamilton(tab, w):
    N = len(tab[0])
    return len(w) == N == len(set(w)) and all(any(t[w[i - 1]] == w[i] for t in tab) for i in range(N))


def no_diagonals(E, st, rng):
    """Replace the diagonals that are left: one of the other two states also leaves one circle."""
    for x in range(E.N):
        if E.free[x] and st[x] == 2:
            for e in (0, 1):
                for y in E.hexagon(x):
                    st[y] = e
                if E.circles(st)[1] == 1:
                    break
            else:
                return None
    return st


def quotient(tab, z):
    """The tables of G/<z>, if <z> is normal. z is a left multiplication."""
    N = len(tab[0])
    cls, rep = [None] * N, []
    for x in range(N):
        if cls[x] is None:
            y = x
            while cls[y] is None:
                cls[y] = len(rep)
                y = z[y]
            rep.append(x)
    quot = [[cls[t[x]] for x in rep] for t in tab]
    assert all(cls[t[x]] == q[cls[x]] for t, q in zip(tab, quot) for x in range(N))
    return quot, cls


def side(tab, a, b, c):
    """The elements x of <b, c> with axa in <b, c>, those of them that are powers of bc, and the order of bc."""
    todo, E = [0], {0}
    for x in todo:
        for t in (tab[b], tab[c]):
            if t[x] not in E:
                E.add(t[x])
                todo.append(t[x])
    la = left(tab, (a,))
    K = {x for x in E if tab[a][la[x]] in E}
    bc, x, rot = word(tab, b, c), 0, set()
    while x not in rot:
        rot.add(x)
        x = bc[x]
    return K, K & rot, len(rot)


RELATIONS = [('cac = aca', (2, 0, 2), (0, 2, 0)), ('cbc = bcb', (2, 1, 2), (1, 2, 1)),
             ('acaca = bcb', (0, 2, 0, 2, 0), (1, 2, 1)), ('bcbcb = aca', (1, 2, 1, 2, 1), (0, 2, 0))]


def ring_three(tab, E):
    """m = 3 with a ring: the relation in G/K, and what sections 7 and 8 of STRAIGHT_THREE.md say."""
    cl, x = set(), 0
    while x not in cl:                                   # K, as the powers of z
        cl.add(x)
        x = E.z[x]
    res = []
    for i, (name, u, v) in enumerate(RELATIONS):
        if word(tab, *(u + tuple(reversed(v))))[0] not in cl:
            continue
        res.append(name)
        a, b = (0, 1) if i % 2 == 0 else (1, 0)
        K, K0, n = side(tab, a, b, 2)
        if i < 2:
            if E.points % 2 == 0:                        # section 7
                assert n % 2 == 0 and K == K0, (name, n, len(K), len(K0))
        else:                                            # section 8: a (bc)^2 a (bc)^2 = 1
            assert word(tab, a, b, 2, b, 2, a, b, 2, b, 2)[0] == 0, name
    assert res, 'a ring without one of the four relations'
    return 'ring, ' + ', '.join(res)


def test(tab, build=True, seed=0, free=False):
    """Returns a line of text with the result, or None if the theorem does not apply. K = 1 is tested if free."""
    if not (all(order(t) == 2 for t in tab) and order(word(tab, 0, 1)) == 3):
        return None
    n, k, rot, _ = overlap(tab)
    m = n // k
    if not rot or k == 1 and not free:
        return None
    N = len(tab[0])
    head = 'order %6d, |ac|, |bc|, |abac| = %d, %d, %d, |K| = %d, m = %d: ' % (
        N, order(word(tab, 0, 2)), order(word(tab, 1, 2)), n, k, m)
    if bipartite(tab) is None:
        return head + 'not bipartite'
    E = Exploded(tab, n, m)
    if m == 1:
        assert E.points == 3
        return head + 'three points'
    q = k
    while q % 2 == 0:
        q //= 2
    i = E.ring()
    if i is not None:
        x = E.position(0, 0, i)
        sh = [E.shifts(E.state([x], E.s, e), E.s) for e in (0, 1)]
        # the odd orders of v with v^n = 1 and v^m != 1
        for o in range(3, n + 1, 2):
            if n % o == 0 and m % o:
                assert any(all(e % o for e in l) for l in sh), (head, o, sh)
        text = ring_three(tab, E) if m == 3 else 'ring'
    else:
        w = E.separate()
        if w is None:
            assert m in (2, 3), head
            assert E.points == (9 if m == 2 else 15), head
            return head + ('nine points' if m == 2 else '15 points')
        for e in (0, 1):
            sh = E.shifts(E.state(w, E.z, e), E.z)
            assert all((y % o for y in sh) for o in range(3, k + 1, 2) if k % o == 0)
            assert {min(y, k - y) for y in sh} <= {1 % k, min(2 % k, -2 % k)}, (head, sh)
        text = 'separate hexagons'
    if E.points % 2:
        return head + text + ', odd number of points'
    if build:
        rng = random.Random(seed)
        two = k // q
        zq = list(range(N))
        for _ in range(q):
            zq = [E.z[x] for x in zq]
        if two == 1:
            tab1, cls = tab, list(range(N))
        else:
            tab1, cls = quotient(tab, zq)
        E1 = Exploded(tab1, m * q, m)
        st1 = E1.search(rng)
        if st1 is not None:
            st1 = no_diagonals(E1, st1, rng)
        assert st1 is not None, head + 'no state found'
        st = [st1[cls[x]] for x in range(N)]
        assert E.circles(st)[1] == 1
        w = E.walk(st)
        assert hamilton(tab, w)
        text += ', Hamilton cycle found'
    return head + text


def letters(r, pairs):
    """A product of transpositions. The letters are 0 to 9, a, b, c, d."""
    p = list(range(r))
    for w in pairs.split():
        x, y = int(w[0], 16), int(w[1], 16)
        p[x], p[y] = y, x
    return tuple(p)


def product(r, M, *gens):
    """Permutations of r letters, next to a dihedral group with 2M elements in which a and b are one reflection."""
    a, b, c = (letters(r, x) if isinstance(x, str) else x for x in gens)
    s = tuple(r + -i % M for i in range(M))
    t = tuple(r + (1 - i) % M for i in range(M))
    return (a + s, b + s, c + t), perm_mul, tuple(range(r + M))


EXAMPLES = [
    (5, 9, '02 13', '13 24', '02'),
    (6, 3, '14 25', '25 34', '01 23 45'),
    (5, 5, '13', '03', '34'),
    (5, 3, '03', '04', '02 34'),
    (8, 5, '26 34', '06 35', '06 12 37 45'),
    (5, 3, '01 24', '13 24', '34'),
    (8, 3, '05 17 24', '13 24 56', '26 37 45'),
    (5, 15, '01 24', '01 23', '14 23'),
    (8, 9, '05 37', '45 67', '15 23'),
    (8, 36, '05 37', '45 67', '15 23'),
    (14, 3, '0c 19 2d 38 45 6a 7b', '06 19 2a 34 5b 78 cd', '01 2a 3d 49 56 7b 8c'),
    (14, 5, '01 2d 34 57 69 8b ac', '09 1c 28 3d 4b 57 6a', '02 19 3b 47 58 6d ac'),
]

EXAMPLES_THREE = [
    (5, 9, '23', '34', '04'),
    (4, 15, '02', '23', '01'),
    (8, 5, '01 37 45', '02 37 56', '13 26 47'),
    (5, 5, '03 14', '02 14', '04 23'),
    (8, 9, '05 23 67', '01 24 67', '14 36 57'),
    (8, 9, '15 47', '07 16', '24 36'),
    (8, 18, '05 13 47', '05 23 46', '02 17 56'),
    (8, 15, '02 13', '05 37', '26 47'),
]


def involution(r, rng):
    while True:
        l = list(range(r))
        rng.shuffle(l)
        p = list(range(r))
        for i in range(rng.randint(1, r // 2)):
            x, y = l[2 * i], l[2 * i + 1]
            p[x], p[y] = y, x
        return tuple(p)


def sample(rng, limit):
    """A random group, or None."""
    r = rng.choice((3, 4, 5, 6, 6, 7, 8))
    M = rng.choice((1, 3, 5, 6, 7, 9, 10, 12, 14, 15, 18, 20, 21, 27, 30))
    a, b, c = (involution(r, rng) for _ in range(3))
    ab = perm_mul(a, b)
    if ab == tuple(range(r)) or perm_mul(perm_mul(ab, ab), ab) != tuple(range(r)):
        return None
    return group(*product(r, M, a, b, c), limit=limit)


def sample_three(rng, limit):
    """A random group with |abac| = 3 |K|, also with K = 1, or None."""
    r = rng.choice((4, 5, 6, 7, 8, 8, 9, 10))
    a, b, c = (involution(r, rng) for _ in range(3))
    one = tuple(range(r))
    ab = perm_mul(a, b)
    if ab == one or perm_mul(perm_mul(ab, ab), ab) != one:
        return None
    s = perm_mul(perm_mul(ab, a), c)
    if s == one or perm_mul(perm_mul(s, s), s) != one:
        return None
    return group(*product(r, rng.choice((1, 3, 5, 6, 7, 9, 12, 15, 18, 21)), a, b, c), limit=limit)


def main():
    if len(sys.argv) > 1:
        rng = random.Random(int(sys.argv[3]))
        seen, count, t0 = set(), {}, time.time()
        while time.time() - t0 < float(sys.argv[2]):
            three = 'three' in sys.argv
            tab = (sample_three if three else sample)(rng, 1500)
            if tab is None:
                continue
            key = tuple([len(tab[0])] + [order(word(tab, *w)) for w in (
                (0, 2), (1, 2), (0, 1, 0, 2), (0, 1, 2), (0, 2, 1, 2))])
            if key in seen:
                continue
            seen.add(key)
            line = test(tab, build='build' in sys.argv, free=three)
            if line is None:
                continue
            m = int(line.split('m = ')[1].split(':')[0])
            text = (('m = %d' % m) if m < 4 else 'm >= 4') + ': ' + line.split(': ')[1]
            count[text] = count.get(text, 0) + 1
        for t in sorted(count):
            print('%4d  %s' % (count[t], t))
        print('%d groups, no failure' % sum(count.values()))
        return
    for e in EXAMPLES + EXAMPLES_THREE:
        t0 = time.time()
        print(test(group(*product(*e))), '(%.1f s)' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
