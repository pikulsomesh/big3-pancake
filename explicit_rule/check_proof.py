"""Check every intermediate claim of PROOF.md by brute force for small n (default 5..8).

Written from the statements in PROOF.md, not from big3_rule.c.
"""
import sys
from itertools import permutations


def after(seq, v):
    """The circular sequence seq read from just after v, without v."""
    i = seq.index(v)
    return seq[i + 1:] + seq[:i]


def orbits(f, points):
    seen, out = set(), []
    for s in points:
        if s in seen:
            continue
        o = []
        while s not in seen:
            seen.add(s)
            o.append(s)
            s = f(s)
        out.append(o)
    return out


def rotations_equal(a, b):
    return len(a) == len(b) and any(a[i:] + a[:i] == b for i in range(len(a)))


def check(n):
    m = n - 1
    phi = {r: r - 1 for r in range(4, m + 1)}
    phi[1] = phi[3] = m

    def in_S0(x, K):
        if x in (1, 2, n):
            return False
        w = after(K, n)
        if w.index(1) > w.index(2):
            w = w[::-1]
        return x == phi[w[0]]

    circle = tuple(range(1, n))
    rots = {circle[i:] + circle[:i] for i in range(m)}
    rots |= {w[::-1] for w in rots}

    def in_S(x, K):
        return K in rots if x == n else in_S0(x, K)

    def T(s, member):
        return s[2:] + (s[1], s[0]) if member(s[0], s[1:]) else s[1:] + (s[0],)

    states = list(permutations(range(1, n + 1)))

    # Lemma 1: T = (B or C) after A, with the choice unchanged by B and C
    for s in states:
        a = s[::-1]
        k = n - 2 if in_S(a[-1], a[:-1]) else n - 1
        b = a[:k][::-1] + a[k:]
        assert b == T(s, in_S)
        assert in_S(b[-1], b[:-1]) == in_S(a[-1], a[:-1])

    # Lemma 2: parent map on W; one loop L_m -> ... -> L_3 -> L_m, reached from everywhere
    W = [w for w in permutations(range(1, n)) if w.index(1) < w.index(2)]

    def f(w):
        x = phi[w[0]]
        return (x,) + tuple(v for v in w if v != x)

    L = {j: tuple(range(j, m + 1)) + tuple(range(3, j)) + (1, 2) for j in range(3, m + 1)}
    for j in L:
        assert f(L[j]) == L[phi[j]]
    for w in W:
        used = [x for x in range(3, n) if in_S0(x, after((n,) + w, x))]
        root = w[0] >= 3 and phi[w[1]] == w[0]
        assert sorted(used) == sorted({phi[w[0]]} | ({w[0]} if root else set()))
        for _ in range(m):
            w = f(w)
        assert w in L.values()

    # Lemma 3: T0 has 4 cycles, with the stated cyclic orders of the points P_i, Q_i
    P = {i: (n,) + circle[i - 1:] + circle[:i - 1] for i in range(1, n)}
    Q = {i: (n,) + tuple((i - 1 - t) % m + 1 for t in range(m)) for i in range(1, n)}
    name = {s: ('P', i) for i, s in P.items()} | {s: ('Q', i) for i, s in Q.items()}
    assert len(name) == 2 * m
    T0 = orbits(lambda s: T(s, in_S0), states)
    assert len(T0) == 4
    want = [
        (('Q', 1),) + tuple(('P', i) for i in range(4, n)) + (('P', 1),),
        (('P', 3),),
        tuple(('Q', i) for i in range(m, 2, -1)) + (('P', 2),),
        (('Q', 2),),
    ]
    got = [tuple(name[s] for s in o if s in name) for o in T0]
    for g in got:
        assert sum(rotations_equal(g, w) for w in want) == 1
    assert sorted(map(len, got)) == sorted(map(len, want))

    # Theorem: T has 2 cycles of length n!/2
    assert [len(o) for o in orbits(lambda s: T(s, in_S), states)] == [len(states) // 2] * 2
    print(f"n={n}: all claims hold", flush=True)


def check_final_permutation(m):
    """Last step of the proof: nu after pi has exactly 2 cycles (pure index arithmetic)."""
    nu = {}
    for c in ([('Q', 1)] + [('P', i) for i in range(4, m + 1)] + [('P', 1)], [('P', 3)],
              [('Q', i) for i in range(m, 2, -1)] + [('P', 2)], [('Q', 2)]):
        for a, b in zip(c, c[1:] + c[:1]):
            nu[a] = b
    pi = {('P', i): ('P', i % m + 1) for i in range(1, m + 1)}
    pi |= {('Q', i): ('Q', (i - 2) % m + 1) for i in range(1, m + 1)}
    assert len(orbits(lambda s: nu[pi[s]], list(pi))) == 2


if __name__ == "__main__":
    for n in map(int, sys.argv[1:] or (5, 6, 7, 8)):
        check(n)
    for m in range(4, 301):
        check_final_permutation(m)
    print("final permutation has 2 cycles for all n = 5..301")
