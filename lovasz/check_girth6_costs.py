"""The numbers in section 6 of GIRTH6.md, as exact fractions."""
from fractions import Fraction as F
from math import comb


def cost(d):
    return F(d, 4) + F(1, d + 1)


def expected(blocks, size):
    """Neighbours in `blocks` blocks of `size` each, blocks coloured independently."""
    return sum(comb(blocks, k) * cost(size * k) for k in range(blocks + 1)) / 2**blocks


for nu, p in ((1, 6), (2, 3), (3, 3), (6, 3)):
    value, budget = expected(nu, 6 // nu), F(3, 2) - F(1, p)
    assert value < budget
    print(f"nu = {nu}: expected {value} < {budget} (p >= {p})")

second_kind = expected(5, 1)
average = (expected(6, 1) + second_kind) / 2
assert average < 1
assert all(cost(d + 2) - 2 * cost(d + 1) + cost(d) > 0 for d in range(5))
print(f"p = 2, nu = 6: {second_kind}, average over a matched pair {average} < 1; C is convex")
