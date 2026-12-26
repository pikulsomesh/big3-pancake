# Checks the numerical claims in the proof of the Contraction Criterion (EVEN.md, section 3), unit m = 1.
# For each size k and each d >= 42 the bounds are linear in (q, e, t, Def), so grids that include the corners suffice.
from itertools import product
CUT = 2.3
def grid(hi, n=12): return [hi*i/n for i in range(n+1)]
bad = 0; tests = 0
def need(ok, what):
    global bad, tests
    tests += 1
    if not ok: bad += 1; print("FAILS", what)
for d in (42, 43, 48, 60, 100, 400):
    eta = 1/d; eps = 2.4*eta
    need(eps <= .0572, "eps")
    for k in range(2, 41):                       # ordinary parts
        qmax = min(eta*k*(k-1), k/2)
        for q, Def in product(grid(qmax), grid(k/6)):
            emax = max(0, min((eta*k*(k-1)-q)/3, (k-Def-2*q)/3))
            for e in grid(emax, 4):
                tmax = k-Def-2*q-3*e
                if tmax < 0: continue
                for t in grid(tmax):
                    l = tmax-t; g = k-2+l-1.2*q
                    if k == 2:
                        need(g >= -eps-1e-9, ("pair", d, q, t))
                        if g < 0: need(t >= 1.5, ("pair t", d, q, t))
                    else:
                        need(g >= .27*t-1e-9, ("share", d, k, q, t, g))
                        if k >= 4: need(g >= .44*t-1e-9, ("share4", d, k, q, t, g))
    # j = 1, n even, ordinary part Y; tQ = t_Q(Y)
    for i in range(0, 3001):
        tQ = i/1000
        if tQ <= 2: need(max(CUT-tQ, CUT-(2-tQ)) >= 1+eps, ("j1 pair", tQ))
        need(max(CUT-tQ, CUT-(3-tQ), 0)+.27*tQ >= 1, ("j1 k=3", tQ))
        need(max(CUT-tQ, 0)+.44*tQ >= 1, ("j1 k>=4", tQ))
    # j = 2, n even, Y1 a negative pair; |B| may be 2, then its cut is 5/3 - 2 eta
    small = 5/3-2*eta
    for t1, t2 in product(grid(2, 80), grid(6, 240)):
        c = max(0, .3+t1-t2, small-t1-t2)
        need(c+.27*t2 >= eps, ("j2 part", t1, t2))
        if t2 <= 2: need(max(c, .3+t2-t1) >= 2*eps, ("j2 pair", t1, t2))
    # special part Y*, k >= 1; tau = incidences of its ordinary points with three-part triples without *
    for k in range(1, 200):
        for tau in grid(k-1):
            for q1 in grid(min((k-1)/6, k-1-tau)):
                g = k-2-1.2*(q1+(k-1-tau-q1)/2)
                need(g >= -1+.9*tau-1e-9, ("Y*", k, tau, q1, g))
    need(.9*1.3 >= 1 and .9*2 >= eps, "payment")
print("tests", tests, "failures", bad)
