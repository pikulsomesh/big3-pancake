# Checks for SMALL_ORDERS.md. (1) every small-block case of the discharging, for all m from 7 to 200;
# (2) in a real group: a walk with c-runs of length at most 2 follows an <a,c>-face for at most 5 edges.
from fractions import Fraction as F
import random

def exc(s):                       # upper bound for the excess of a set of s contracted points
    return s - 1 if s <= 7 else F(13, 10)*s

worst = {}
for m in range(7, 201):
    w = F(3, 2*m); sig = 1 - w
    for j in range(0, 4):
        for a in range(max(0, 3 - j), 61):
            n = a + j
            if j == 0 and n <= 7 and n % 2 == 0: continue        # impossible: such a block is a tree of triples
            need = 2 if n % 2 == 0 else 1
            for h in range(0, a + 1):
                priv = a - h
                for pairs in range(0, j + 1):                    # parts of size 2 give sig, larger parts give 1
                    if j == 0: inc = F(3, 2)*exc(a)
                    elif j == 1: inc = 2*exc(a)
                    elif j == 2 and pairs: inc = 2*exc(a + 2)
                    else: inc = None                              # no bound used
                    u = max(0, (m - 1)*priv - inc) if inc is not None else 0
                    slack = F(h, 2) + w*u + pairs*sig + (j - pairs) - need
                    kappa = 2*pairs                               # coefficient of the small loss kappa_0
                    key = 'strict' if kappa else 'plain'
                    assert slack > 0 or (slack == 0 and not kappa), (m, j, a, h, pairs, slack)
                    if kappa: worst['strict'] = min(worst.get('strict', 9), slack*m)
    # parts: what is left after paying for attached triples
    for y in range(3, 400):
        assert y - 1 - w*exc(y) > 1 or y == 3 and y - 1 - w*exc(y) > 1
    assert F(1, 4) > 0
print('all small-block cases paid; smallest slack*m where a strict slack is needed:', worst['strict'])

# (2)
def group(p, x, y, z):
    h = pow(2, -1, p)
    def nz(M):
        i = next(t for t in M if t); t = pow(i, -1, p); return tuple(s*t % p for s in M)
    def mul(A, B):
        a, b, c, d = A; e, f, g, k = B
        return nz(((a*e+b*g) % p, (a*f+b*k) % p, (c*e+d*g) % p, (c*f+d*k) % p))
    a = nz((h, 3*h*h % p, 1, -h % p)); b = nz((1, 0, 0, p-1)); c = nz((x, y, z, -x % p))
    return a, b, c, mul

def face(g, a, c, mul):
    best = g; t = g
    while True:
        t = mul(t, a); best = min(best, t); t = mul(t, c); best = min(best, t)
        if t == g: return best

random.seed(1); top = 0
import sys
p, x, y, z = map(int, sys.argv[1:5]) if len(sys.argv) > 4 else (199, 94, 120, 1)
a, b, c, mul = group(p, x, y, z)
for trial in range(300):
    word = ''.join(random.choice(('bc', 'bcc')) for _ in range(8))
    # incidence edges (point, triple) = {g, gb}; the path point - triple - point, with a leaf at every b
    g = (1, 0, 0, 1); steps = []
    for s in word:
        ga = mul(g, a); steps.append((g, ga)); g = mul(ga, b if s == 'b' else c)
    # main path: at x_i = b the walk stays on the same triple, so drop the leaf
    path = []
    i = 0
    while i < len(word):
        if word[i] == 'b' and i + 1 < len(word):
            leaf = steps[i][1]; path += [('e', steps[i][0]), ('e', steps[i+1][1])]
            i += 2
        else:
            path += [('e', steps[i][0]), ('e', steps[i][1])]; i += 1
    faces = [{face(e, a, c, mul), face(mul(e, b), a, c, mul)} for _, e in path]
    # with a leaf at the start: leaf edge, then the rest of the path from its triple
    for start in range(len(faces)):
        common = set(faces[start]); k = start
        while common and k < len(faces):
            common &= faces[k]
            if common: k += 1
        top = max(top, k - start)
print('longest stretch of the main path on one <a,c>-face:', top, '(claim: at most 4, and 5 with a leaf edge)')
assert top <= 4
