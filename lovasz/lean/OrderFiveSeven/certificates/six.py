#!/usr/bin/env python3
"""Checked/Six*.lean: the six points of the walk (abacac)^2 = 1.  Usage: python3 six.py BIN OUT"""
import sys
from certs import *
BIN, OUT = sys.argv[1:3]; GEN[0] = BIN + '/gen'
dw = lambda y: 'bc' * (y // 2) + 'b' * (y % 2)
P = ['', 'ab', 'abac', 'abacac', 'abacacab', 'abacacabac', 'abacba', 'abacacabacba']; W0 = 'abacacabacac'
E = {(0, 1, 0), (1, 2, 0), (2, 3, 0), (3, 4, 0), (4, 5, 0), (0, 2, 1), (0, 5, 13), (3, 5, 1)}
even = lambda L: [w for w in L if len(w) % 2 == 0]
pairs = [w for i in range(8) for j in range(i + 1, 8) for w in even([P[i] + dw(y) + P[j][::-1] for y in range(14)])]
edges = lambda i: [w for j in range(i + 1, 6) for y in range(14) if (i, j, y) not in E
                   for w in even([P[i] + dw(y) + 'a' + dw(z)[::-1] + P[j][::-1] for z in range(14)])]
def write(name, st, L):
    cs = many(lambda w: cd(gen(7, 7, [W0, w], None, 'd', 30000)), L)
    open(f'{OUT}/Checked/{name}.lean', 'w').write(f'''import OrderFiveSeven.SixLoop

/-! Certificates for the six points of the walk `(abacac)² = 1`. Written by `certificates/six.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

theorem {name[0].lower() + name[1:]} : ∃ cs, runL 7 7 [sixW] ({st}.map fun w => [w]) cs = true := ⟨[
''' + ',\n'.join(cs) + '], by decide +kernel⟩\n\nend OrderFiveSeven\n')
write('SixP', 'pairL', pairs)
for i in range(5): write(f'SixE{i}', f'(edgeL {i})', edges(i))
