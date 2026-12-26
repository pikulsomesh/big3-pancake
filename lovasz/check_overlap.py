# Checks for UNIFORM.md, Lemma 7: finite checks of the numeric steps, and the overlap |D cap aDa| for
# the matrices of RANDOM_WALKS.md at all primes (not only the class used there).
from fractions import Fraction as F
from check_class import isp, run

worst = 10
for lam in range(4, 61, 2):
    for d in [2*lam*lam, 2*lam*lam + 1, 3*lam*lam]:
        theta = F(lam*(lam - 1), d)
        for k in range(lam, 2*lam - 3):              # small Y0: lam <= k <= 2 lam - 4
            assert k <= d - 4
            need = F(k*k, 2*d - 14)
            # cost per edge of the two kinds of block is at most k/(d(2d-14))
            assert F(k, d)/(2*d - 6) <= F(k, d*(2*d - 14)) and F(2, d)/(d - 7) <= F(k, d*(2*d - 14))
            worst = min(worst, 2 - theta - max(need, 1))
        for k in range(lam, min(2*lam - 3, 40)):
            for s in range(1, d - k + 1, max(1, d//50)):   # edges leaving a set of s singles
                assert s*(d - s + 1 - k) >= d - k
print('smallest slack', worst)
assert worst > 0

sizes = {}
for p in range(29, 700):
    if isp(p):
        cls, H, m, l, _, _ = run(p, False)
        sizes[H] = sizes.get(H, 0) + 1
print('primes 29..700 with D cap aDa trivial / not trivial:', sizes.get(True), sizes.get(False))
