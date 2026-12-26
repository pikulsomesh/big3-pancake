"""Inequalities of FACE_DENSE.md, checked with exact fractions for every degree d from 60 to 400. Here m stands for d/2
(a fraction if d is odd) and everything is counted in units of mu = 2|bc|/d triples.

C and T are as in the file: C >= 0, C + T >= A, and T is bounded by the number of pairs. The checks take the worst T.
"""
from fractions import Fraction as Q


def ceil_two_thirds(m):  # ceil(d/3)
    return int(-(-2 * m // 3))


def phi(m):
    k0 = ceil_two_thirds(m)
    return min([i * (2 * m - i + 1) for i in range(k0, 2 * k0 - 1)] + [2 * m * k0])


def worst(A, tmax, gain):
    """Least value of C + gain * T with C >= max(0, A - T), 0 <= T <= tmax (piecewise linear: look at the corners)."""
    return min(max(Q(0), A - t) + gain * t for t in {Q(0), Q(tmax), min(Q(tmax), max(Q(0), A))})


for d in range(60, 401):
    m = Q(d, 2)
    k0, ph = ceil_two_thirds(m), phi(m)
    # Blocks without Y0, section 4. (range, lower bound A for C + T)
    cases = [(b, Q(b) * (3 * m / 2 - b + 1) / 2) for b in range(2, k0)]
    cases += [(None, Q(ph, 2) - m * m / 5)]  # b and the complement of B at least k0
    for b, A in cases:
        pairs = b * (b - 1) // 2 if b else 10 ** 9
        two = min(2 * m, 2 * b) if b else 2 * m
        big = b if b else 10 ** 9
        if big >= 3:
            assert A >= 2 * m                                             # j = 0
            assert worst(A, min(two, pairs), 0) >= m + Q(4, 3)            # j = 1, a pair, n even
            assert worst(A, pairs, Q(2, 7)) >= m                          # j = 1, larger, n even
        assert worst(A, min(two, pairs), 0) >= Q(4, 3)                    # j = 1, a pair, n odd
        assert worst(A, 2 * two, 0) >= Q(8, 3)                            # j = 2, two pairs
        # j = 2, one pair (T1 <= two, no gain) and one larger part (gain 2/7)
        assert min(worst(A - t1, 10 ** 9, Q(2, 7)) for t1 in (Q(0), Q(two))) >= Q(4, 3)
    # complement of B smaller than k0: C >= 14 |S| m / 15 with l >= 4
    assert 56 * m / 15 >= 2 * m
    # Blocks with Y0, section 5: no set of size 2 <= b < k0 (first kind: b >= 3)
    for b in range(2, k0):
        if b >= 3:
            assert b * 3 * m / 4 > b * (b - 1) + 2 * m
        assert b * 3 * m / 4 > b * (b - 1) + Q(8, 3) + 2 * b
    # three large sets do not fit
    assert 3 * ph > 2 * m * m + 3 * (4 * m + 3)
    # two large sets do not fit if |S| <= 8m/9
    assert 2 * ph > 2 * m * (8 * m / 9)
    # parts: a part with k >= 3 points can pay 4/3 for each triple it hosts and give 2/7 of t
    for k in list(range(3, d + 10)) + [2 * d, 3 * d]:
        q = min(Q(k * (k - 1), 2), m * k / 2)
        assert m * (k - 2) - Q(4, 3) * q - Q(2, 7) * (m * k - 2 * q) >= 0, (d, k)
print("all inequalities hold for d = 60, ..., 400")
