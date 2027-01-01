#!/usr/bin/env python3
"""Examples for STRAIGHT_OVERLAP.md.

Each example is a group given by three involutions a, b, c with (ab)^3 = 1. The script looks at the
whole group G: it lists D = <aba, c>, aDa and the overlap K, checks that K consists of k powers of
abac and that K is normal, and checks the hypotheses of STRAIGHT.md for G/K. It then finds a Hamilton
cycle of the Cayley graph of G/K by the construction of STRAIGHT.md (check_straight.py), writes it as a
word in a, b, c, and walks this word k times in G.

If k is a power of 2, Theorem 1 says that the walk visits every element of G exactly once. For k = 3
and k = 6 it may close up too early; the script counts how often this happens. For the group of order 297,648
only the hypotheses are checked.

usage: python3 check_straight_overlap.py        (less than a minute)
"""
import random
import sys

from check_straight import System, group, order, perm, perm_mul, word


def orbit(tabs):
    """The elements that are products of the elements with the given tables."""
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for t in tabs:
            if t[x] not in seen:
                seen.add(t[x])
                todo.append(t[x])
    return seen


def overlap(tab):
    """n = |abac|, k = |K|, whether K consists of powers of abac, and the tables of G/K."""
    aba, aca, s = word(tab, 0, 1, 0), word(tab, 0, 2, 0), word(tab, 0, 1, 0, 2)
    K = orbit([aba, tab[2]]) & orbit([tab[1], aca])
    n, k = order(s), len(K)
    if not K <= orbit([s]):
        return n, k, False, None
    z = word(tab, *([0, 1, 0, 2] * (n // k)))
    assert orbit([z]) == K
    N = len(tab[0])
    cls, rep = [None] * N, []
    for x in range(N):
        if cls[x] is None:
            y = x
            for _ in range(k):
                cls[y] = len(rep)
                y = z[y]
            assert y == x
            rep.append(x)
    quot = [[cls[t[x]] for x in rep] for t in tab]
    for t, q in zip(tab, quot):                   # K is normal: the classes are mapped to classes
        assert all(cls[t[x]] == q[cls[x]] for x in range(N))
    return n, k, True, quot


def lift(tab, quot, w, k):
    """Walk the closed walk w of G/K, as a word, k times in G. Is it a Hamilton cycle?"""
    gens = []
    for i in range(len(w)):
        x, y = w[i - 1], w[i]
        gens.append(next(j for j in range(3) if quot[j][x] == y))
    seen, x = set(), 0
    for _ in range(k):
        for j in gens:
            x = tab[j][x]
            seen.add(x)
    return x == 0 and len(seen) == len(tab[0]) == k * len(w)


def run(name, gens, mul, one, build=True, tries=3):
    tab = group(gens, mul, one)
    assert all(order(t) == 2 for t in tab) and order(word(tab, 0, 1)) == 3
    n, k, rot, quot = overlap(tab)
    print('%s, order %d: |ac| = %d, |bc| = %d, |abac| = %d, overlap of %d %s' % (
        name, len(tab[0]), order(word(tab, 0, 2)), order(word(tab, 1, 2)), n, k,
        'powers of abac' if rot else 'elements, NOT ONLY POWERS OF abac'), flush=True)
    if not rot:
        return False
    S = System('three', quot)
    m = S.h1()
    two = k & (k - 1) == 0
    ok = m == n // k and (m >= 27 or m >= 6 and m % 2 == 0) and S.points % 2 == 0
    print('   G/K: order %d, |abac| = %s, %d points, %sbipartite: %s' % (
        S.size, m, S.points, '' if S.bipartite() else 'not ',
        'hypotheses hold' if ok and two else 'hypotheses hold except that k is not a power of 2' if ok
        else 'HYPOTHESES FAIL'), flush=True)
    if not ok or not build:
        return ok
    good = 0
    for i in range(tries):
        w = S.cycle(random.Random(i))
        assert w is not None and S.is_hamilton(w)
        good += lift(tab, quot, w, k)
    print('   %d cycles of G/K walked %d times in G: %d Hamilton cycles' % (tries, k, good), flush=True)
    return good == tries or not two


# --- groups of 2 x 2 matrices of determinant 1 or -1 over Z/p, not up to scalars ----------------------
def matrices(p, *gens, **kw):
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p)
    return run('Matrices over Z/%d' % p, gens, mul, (1, 0, 0, 1), **kw)


# --- a permutation group, and next to it a dihedral group with 2M elements ------------------------------
def dihedral(r, M, *gens, **kw):
    """a and b act on M more letters as one reflection, c as another one."""
    a, b, c = (perm(r, x) for x in gens)
    s = tuple(r + -i % M for i in range(M))
    t = tuple(r + (1 - i) % M for i in range(M))
    return run('Permutations of %d letters with a dihedral group of order %d' % (r, 2 * M),
               (a + s, b + s, c + t), perm_mul, tuple(range(r + M)), **kw)


def examples():
    ok = True
    print('Theorem 1, overlap of 2 powers of abac (the matrix -1)')
    ok &= matrices(11, (0, 2, 6, 0), (6, 7, 6, 5), (1, 4, 0, 10))
    ok &= matrices(13, (10, 9, 2, 3), (4, 1, 11, 9), (10, 12, 8, 3))
    ok &= matrices(17, (13, 15, 16, 4), (13, 5, 14, 4), (5, 2, 5, 12))
    ok &= matrices(53, (25, 19, 9, 28), (38, 52, 12, 15), (33, 27, 50, 20), build=False)
    print('Theorem 1, overlap of 4 and 8 powers of abac')
    ok &= dihedral(8, 8, '05 37', '45 67', '15 23')
    ok &= dihedral(8, 8, '01 26 45', '03 26 47', '06 13')
    ok &= dihedral(8, 16, '05 37', '45 67', '15 23')
    print('Not covered: the order of the overlap is not a power of 2')
    ok &= dihedral(8, 9, '05 37', '45 67', '15 23', tries=12)
    ok &= dihedral(8, 36, '05 37', '45 67', '15 23', tries=12)
    return ok


if __name__ == '__main__':
    sys.exit(0 if examples() else 1)
