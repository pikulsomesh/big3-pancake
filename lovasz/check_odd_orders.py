"""ODD_ORDERS.md, section 4: one explicit group that satisfies all hypotheses of the Theorem,
with |ac| and |bc| both odd.  Python only, about half a minute.

The group is PGL(2, p) with b = (0 1; 1 0), c = (0 g; 1 0), g of prime order m, and
a = (x y; z -x), x^2 = y^2 + yz + z^2.  Condition (G) is tested through
    a y1 a y2 a y3 a y4 = 1   <=>   a y1 a = y4^-1 (a y3^-1 a) y2^-1,
so two matrices a y a may not be equal up to factors from D on both sides.  The test is first
compared with a direct search over all words, on small groups where (G) holds or fails."""
import random
from itertools import product
from math import log

BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)   # Miller-Rabin is exact below 3 * 10^23


def prime(n):
    if n < 2:
        return False
    for q in BASES:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for q in BASES:
        x = pow(q, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def mul(P, Q, p):
    return ((P[0] * Q[0] + P[1] * Q[2]) % p, (P[0] * Q[1] + P[1] * Q[3]) % p,
            (P[2] * Q[0] + P[3] * Q[2]) % p, (P[2] * Q[1] + P[3] * Q[3]) % p)


def scalar(M):
    return M[1] == 0 == M[2] and M[0] == M[3]


def inv(t, p):
    return pow(t, p - 2, p)


def triple(p, m, rng):
    """g of prime order m, and a, b, c with (ab)^3 = 1; all entries of a are nonzero"""
    k = (p - 1) // m
    g = 1
    while g == 1:
        g = pow(rng.randrange(2, p), k, p)
    while True:
        y, z = rng.randrange(1, p), rng.randrange(1, p)
        s = (y * y + y * z + z * z) % p
        x = pow(s, (p + 1) // 4, p)                    # p = 3 mod 4
        if x and x * x % p == s and (y + z) % p:
            return g, (x, y, z, p - x), (0, 1, 1, 0), (0, g, 1, 0)


def dihedral(g, m, p):
    """(is it 1 or b, matrix) for the 2m elements of D = <b, c>"""
    out, t = [], 1
    for i in range(m):
        out.append((i == 0, (1, 0, 0, t)))
        out.append((i == 0, (0, t, 1, 0)))
        t = t * g % p
    return out


def condition_G(p, m, g, a):
    """(G), by comparing the matrices a y a; None if one of them has a zero entry"""
    rows = [a]                                         # stands for the words with three letters a
    for trivial, Y in dihedral(g, m, p):
        if not trivial:
            M = mul(a, mul(Y, a, p), p)
            if not all(M):
                return None                            # a zero entry: not decided here
            rows.append(M)
    classes = {}
    for n, (A, B, C, E) in enumerate(rows):
        u = B * C * inv(A * E, p) % p                  # factors from D keep u or invert it
        classes.setdefault(min(u, inv(u, p)), []).append(n)
    for L in classes.values():
        for i in L:
            A, B, C, E = rows[i]
            for turn, M in enumerate(((A, B, C, E), (C, E, A, B), (B, A, E, C), (E, C, B, A))):
                for j in L:
                    if i == j and turn == 0:
                        continue                       # y2 = y4 = 1, not a relation of (G)
                    N = rows[j]
                    if M[1] * M[2] * N[0] * N[3] % p != N[1] * N[2] * M[0] * M[3] % p:
                        continue
                    s = N[1] * M[0] * inv(N[0] * M[1], p) % p
                    t = N[2] * M[0] * inv(N[0] * M[2], p) % p
                    if pow(s, m, p) == 1 == pow(t, m, p):
                        return False
    return True


def condition_G_direct(p, m, g, a):
    """(G), all words with at most 4 letters a"""
    letters = [mul(a, Y, p) for trivial, Y in dihedral(g, m, p) if not trivial]
    for r in range(1, 5):
        for word in product(letters, repeat=r):
            M = (1, 0, 0, 1)
            for w in word:
                M = mul(M, w, p)
            if scalar(M):
                return False
    return True


def control():
    rng, seen = random.Random(3), {True: 0, False: 0}
    for m, primes in ((3, range(19, 400)), (5, range(11, 1500)), (7, range(400, 4000))):
        ps = [p for p in primes if prime(p) and p % 4 == 3 and (p - 1) % m == 0]
        for _ in range(60 if m < 7 else 12):
            p = rng.choice(ps)
            g, a, b, c = triple(p, m, rng)
            x = condition_G(p, m, g, a)
            if x is None:
                continue
            y = condition_G_direct(p, m, g, a)
            seen[y] += 1
            assert x == y, (p, m, g, a, x, y)
    print("control: the test of (G) agrees with the search over all words;",
          f"(G) holds in {seen[True]} and fails in {seen[False]} small cases")


def example():
    rng = random.Random(1)
    m = 170001
    while not prime(m):
        m += 2
    k = 2 * 10 ** 8
    while not (prime(k * m + 1) and (k * m + 1) % 4 == 3):
        k += 2
    p = k * m + 1
    while True:
        g, a, b, c = triple(p, m, rng)
        power, base, e = (1, 0, 0, 1), mul(a, c, p), (p - 1) // 2
        while e:                                       # (ac)^((p-1)/2) = 1, and (p-1)/2 is odd
            if e % 2:
                power = mul(power, base, p)
            base, e = mul(base, base, p), e // 2
        if scalar(power):
            break
    for t in (a, b, c):
        assert scalar(mul(t, t, p)) and not scalar(t)
    ab = mul(a, b, p)
    assert scalar(mul(ab, mul(ab, ab, p), p)) and not scalar(ab)
    v = p * (p * p - 1) // (2 * m)                     # G = PGL(2, p), see the page
    need = 20000 * (log(v) / log(m) + 1)
    print(f"p = {p}, |bc| = {m}, g = {g}, a = {a}")
    print(f"needed: |bc| >= {need:.0f}; |ac| odd; v = {v} is {'even' if v % 2 == 0 else 'odd'}")
    assert need < m - 1 and condition_G(p, m, g, a)
    print("condition (G) holds: all hypotheses of the Theorem are satisfied")


control()
example()
