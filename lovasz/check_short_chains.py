"""SHORT_CHAINS.md, section 3: an explicit group that satisfies all hypotheses of the Theorem and
has closed chains of 3 hexagons, with |ac| and |bc| both odd.  Python only, a few seconds.

G = PGL(2, p), p = 3 mod 4, b = (0 1; 1 0), c = (0 s; 1 0), s a square of order m = (p-1)/2,
a = (1 w; z -1), w^2 + wz + z^2 = 1, wz a nonzero square.  The facts proved on the page
(D n aDa = 1, at most 8 common neighbours, the 3-chain) are first tested on small p by listing
all elements of D and all points at distance 2."""
import random
from collections import Counter


def prime(n):
    if n % 2 == 0:
        return n == 2
    q = 3
    while q * q <= n:
        if n % q == 0:
            return False
        q += 2
    return n > 1


def primes(n):
    out, q = [], 2
    while q * q <= n:
        if n % q == 0:
            out.append(q)
            while n % q == 0:
                n //= q
        q += 1
    return out + [n] if n > 1 else out


def mul(P, Q, p):
    return ((P[0] * Q[0] + P[1] * Q[2]) % p, (P[0] * Q[1] + P[1] * Q[3]) % p,
            (P[2] * Q[0] + P[3] * Q[2]) % p, (P[2] * Q[1] + P[3] * Q[3]) % p)


def norm(M, p):
    """the matrix up to scalars"""
    u = pow(next(t for t in M if t), p - 2, p)
    return tuple(t * u % p for t in M)


def square(t, p):
    return pow(t, (p - 1) // 2, p) == 1


def order(M, p):
    """order in PGL(2, p); it divides p - 1, p or p + 1"""
    def trivial(n):
        P, B = (1, 0, 0, 1), M
        while n:
            if n % 2:
                P = mul(P, B, p)
            B, n = mul(B, B, p), n // 2
        return P[1] == 0 == P[2] and P[0] == P[3]
    n = next(n for n in (p - 1, p, p + 1) if trivial(n))
    for q in primes(n):
        while n % q == 0 and trivial(n // q):
            n //= q
    return n


def generator(p):
    """a square of order m = (p-1)/2"""
    m = (p - 1) // 2
    fac = primes(m)
    s = 4
    while any(pow(s, m // q, p) == 1 for q in fac) or not square(s, p):
        s = s + 1
    return s


def kappa(M, p):
    return M[0] * M[3] * pow(M[0] * M[3] - M[1] * M[2], p - 2, p) % p


def light(p, s, w, z, bound):
    """does some x = (bc)^i or (bc)^i b in D, x not 1 or b, |i| < bound, have the invariant of
    DaD at axa?  If not, every 3-chain has turns of at least `bound`."""
    a = (1, w, z, p - 1)
    good = {kappa(a, p), (1 - kappa(a, p)) % p}
    r = pow(s, p - 2, p)
    for g in (s, r):
        t = 1
        for _ in range(1, bound):
            t = t * g % p
            for x in ((t, 0, 0, 1), (0, t, 1, 0)):
                if kappa(mul(a, mul(x, a, p), p), p) in good:
                    return True
    return False


def small(p):
    """the facts of the page, for all pairs (w, z)"""
    s, m = generator(p), (p - 1) // 2
    D = [(pow(s, i, p), 0, 0, 1) for i in range(m)] + [(0, pow(s, i, p), 1, 0) for i in range(m)]
    inD = {norm(d, p) for d in D}
    pairs, most = 0, 0
    for w in range(1, p):
        for z in range(1, p):
            if (w * w + w * z + z * z) % p != 1 or not square(w * z, p):
                continue
            pairs += 1
            a = (1, w, z, p - 1)
            assert sum(norm(mul(a, mul(d, a, p), p), p) in inD for d in D) == 1      # only d = 1
            t = pow(w * pow(z, p - 2, p), 2, p)
            ar = mul(a, (0, t, 1, 0), p)
            assert (0, t, 1, 0) in [(0, d[1], 1, 0) for d in D if d[0] == 0]
            assert norm(mul(ar, mul(ar, ar, p), p), p) == (1, 0, 0, 1)
            # common neighbours of the point D and any other point: 2-step paths, by end point
            count, names = Counter(), {}
            for x in D:
                M = mul(x, a, p)                                 # the neighbours are the points xaD
                for y in D:
                    N = mul(M, mul(y, a, p), p)
                    count[point(N, p)] += 1
                    if p < 20:                                   # the name fits the coset
                        coset = min(norm(mul(N, d, p), p) for d in D)
                        assert names.setdefault(point(N, p), coset) == coset
            assert len(set(names.values())) == len(names)
            count.pop(point((1, 0, 0, 1), p))
            most = max(most, max(count.values()))
            # the invariant finds every x with axa in DaD
            DaD = {norm(mul(mul(x, a, p), y, p), p) for x in D for y in D}
            good = {kappa(a, p), (1 - kappa(a, p)) % p}
            for x in D:
                M = mul(a, mul(x, a, p), p)
                if norm(M, p) in DaD:
                    assert kappa(M, p) in good
    assert most <= 8
    return pairs, most


def point(N, p):
    """a name for the coset ND: the pair of points N(oo), N(0), and the class of N modulo the
    squares in the diagonal group, for both orders"""
    def name(A):
        inv = lambda t: pow(t, p - 2, p)
        u = A[0] * inv(A[2]) % p if A[2] else p
        v = A[1] * inv(A[3]) % p if A[3] else p
        x = A[2] if A[2] else A[0]
        y = A[3] if A[3] else A[1]
        return u, v, square(x * y % p, p)
    return min(name(N), name((N[1], N[0], N[3], N[2])))


def example():
    J, rng = 8, random.Random(1)
    p = 2 * 1600000 * J + 1
    while not (p % 4 == 3 and prime(p)):
        p += 2
    m, s = (p - 1) // 2, generator(p)
    while True:
        r = rng.randrange(2, p)                                  # r = w/z, a square
        n = (r * r + r + 1) % p
        if not square(r, p) or not square(n, p):
            continue
        z = pow(pow(n, (p + 1) // 4, p), p - 2, p)
        w = r * z % p
        a, b, c = (1, w, z, p - 1), (0, 1, 1, 0), (0, s, 1, 0)
        if (w - z) % p and order(mul(a, c, p), p) % 2 and not light(p, s, w, z, 1600 * J):
            break
    assert (w * w + w * z + z * z) % p == 1 and square(w * z, p)
    assert order(mul(a, b, p), p) == 3 and order(mul(b, c, p), p) == m and m >= 1600000 * J
    print(f"p = {p}, s = {s}, w = {w}, z = {z}")
    print(f"|bc| = {m} and |ac| = {order(mul(a, c, p), p)} are odd, every turn of a 3-chain >= {1600 * J}")


for p in (11, 19, 23, 31):
    pairs, most = small(p)
    print(f"p = {p}: facts hold for all {pairs} pairs (w, z); most common neighbours {most}")
example()
