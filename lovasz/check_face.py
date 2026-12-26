"""Inequalities of FACE.md, section 5, checked over all integers in a range (the file proves them by hand).

phi(m) bounds the edges leaving a set when it and its complement have at least ceil(2m/3) points. A failure needs r0 sets of the
first kind, r1 of the second kind, p lost outer points and G = total of F over the first kind with
    0 <= G <= (r0 - 2) m + r1 + p,   (r0 + r1) phi <= 2 G + r1 (4m - 4) + 2 l (m - 1) - 2 p,   0 <= p <= l.
The second line is only available when r0 + r1 >= 2. Prints which (r0, r1) survive, for even l from 4 to m.
"""


def phi(m):
    k0 = -(-2 * m // 3)
    return min([a * (2 * m - a + 1) for a in range(k0, 2 * k0 - 1)] + [2 * m * k0])


survivors = {}
for m in range(4, 61):
    ph = phi(m)
    assert 9 * ph >= 8 * m * m
    for l in range(4, m + 1, 2):
        for r0 in range(0, 8):
            for r1 in range(0, 3 * m):
                for p in range(0, l + 1):
                    top = (r0 - 2) * m + r1 + p
                    if top < 0:
                        continue
                    if r0 + r1 >= 2 and (r0 + r1) * ph > 2 * top + r1 * (4 * m - 4) + 2 * l * (m - 1) - 2 * p:
                        continue
                    survivors.setdefault((r0, r1), []).append((m, l))
                    assert 9 * l > 8 * m
for key, where in sorted(survivors.items()):
    print("r0 = %d, r1 = %d: %d pairs (m, l), first %s" % (*key, len(set(where)), where[0]))
assert set(survivors) <= {(1, 0), (1, 1), (2, 0)}
print("no survivor with l <= 8m/9")
