#!/usr/bin/env python3
"""Checked/FamilyTwo*.lean: the reasons that make the powers of (babcbc)^2 a normal subgroup.  Usage: python3 family_two.py BIN OUT"""
import sys
from certs import *
BIN, OUT = sys.argv[1:3]; GEN[0] = BIN + '/gen'
def digits(n):
    s = '%x' % n; return tuple(int(x, 16) for x in s.zfill(3 if len(s) < 4 else 4))
cyc = lambda n: W(digits(n)); lst = lambda w: '[' + ', '.join(str('abc'.index(x)) for x in w) + ']'
ew = lambda x: 'ac' * (x // 2) + 'a' * (x % 2)
listU = lambda l: ['b' + ew(i) + 'b' + ew(j) for i in range(1, 2 * l) for j in range(i, 2 * l) if (i + j) % 2 == 0]
V = 'babcbcbabcbc'
one = [1193]
two = [(9509, 17733), (9509, 13685), (9509, 22102), (9509, 23389), (9509, 18077), (17733, 13685), (17733, 22102), (17733, 23389), (17733, 18077), (13685, 22102), (13685, 23389), (13685, 18077), (22102, 23389), (22102, 18077), (23389, 18077)]
J = [(f'.one {n}', [cyc(n)]) for n in one] + [(f'.two ({x}, {y})', [cyc(x), cyc(y)]) for x, y in two]
def ed(R, w):
    A, n, S, _ = parts(gen(7, 7, R, w, 'e', 30000)); return f'⟨⟨{A}, {n}, {S}⟩, by decide +kernel⟩'
names = []
for k in range(0, len(J), 4):
    s = f'''import OrderFiveSeven.Reasons

/-! The second family, part {k // 4}: these reasons imply that `a`, `b` and `c` invert `(babcbc)²`, and that `a` and `b` can be exchanged.
Written by `certificates/family_two.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

'''
    for i, (r, R) in list(enumerate(J))[k:k + 4]:
        names.append(i)
        cs = many(lambda w: cd(gen(7, 7, R + [w], None, 'd', 30000)), listU(7))
        s += f'theorem famTwo_{i} : TwoOk ({r}) where\n'
        for x in 'abc': s += f'  x{x} := {ed(R, x + V + x + V)}\n'
        s += '  u := ⟨[\n' + ',\n'.join(cs) + '], by decide +kernel⟩\n\n'
    open(f'{OUT}/Checked/FamilyTwo{k // 4}.lean', 'w').write(s + 'end OrderFiveSeven\n')
print('def famTwo : List Reason := [' + ', '.join(r for r, _ in J) + ']')
