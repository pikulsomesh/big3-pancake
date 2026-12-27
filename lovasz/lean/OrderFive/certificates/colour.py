#!/usr/bin/env python3
"""Tables for OrderFive/Short.lean and OrderFive/Colour.lean. Usage: python3 colour.py OUT"""
import re, sys
from dihedral import *
OUT = sys.argv[1]
CL = [(0,), (1,), (2,), (3,), (5,), (6, 11), (8,), (7, 9), (4, 10), (11, 12), (4, 7, 11)]
P = [(d, e) for d in range(10) for e in range(2, 10)]
def mask(l):
    m = 0
    for y in range(10):
        w = l + [y]
        if (sum(w) + len(w)) % 2: continue
        t, n = red(w)
        if not t: m |= (n[0] == 0) << 13
        elif len(n) > 2 and canon(n) in OPEN: m |= 1 << OPEN.index(canon(n))
    return m
M4 = [mask([inv(e), x, f]) for e in range(2, 10) for x in range(10) for f in range(2, 10)]
M3 = [mask([inv(e), x]) for e in range(2, 10) for x in range(10)]
pack = lambda v, b: hex(sum(x << (b * i) for i, x in enumerate(v)))
def colours(cl):
    m = 1 << 13 | sum(1 << i for i in cl); par = list(range(91))      # d: neighbours, 10: centre, 11...: paths
    def fd(i):
        while par[i] != i: i = par[i]
        return i
    def join(i, j): i, j = fd(i), fd(j); par[max(i, j)] = min(i, j)
    for i, (d, e) in enumerate(P):
        for d2 in range(10):
            if M3[(e - 2) * 10 + mul(inv(d), d2)] & m: join(11 + i, d2)
        for j, (d2, e2) in enumerate(P):
            if M4[((e - 2) * 10 + mul(inv(d), d2)) * 8 + e2 - 2] & m: join(11 + i, 11 + j)
    return [fd(i) for i in range(91)]
bits = lambda L: hex(sum(1 << n for n in L))
ns = []
for f in ('Short1', 'Short2', 'Short3', 'Short4', 'ShortFinite'):
    ns += eval(re.search(r'def \w+ : List ℕ := (\[.*?\])', open(f'{OUT}/Checked/{f}.lean').read())[1])
open(f'{OUT}/Data/Colours.lean', 'w').write(f'''/-! Tables for `Short.lean` and `Colour.lean`. Written by `certificates/make.sh`. -/

namespace OrderFive

/-- the excluded and the finite relations, as a set of bits -/
def exBits : Nat := {bits(ns)}

/-- 14 bits for each `(e, x, f)`: the open relations that can be the reason for `a e⁻¹ a x a f a ∈ D`, bit 13: it always holds -/
def tab4 : Nat := {pack(M4, 14)}

/-- the same for `a e⁻¹ a x a ∈ D` -/
def tab3 : Nat := {pack(M3, 14)}

/-- the sets of open relations that can hold together, with bit 13 -/
def cliques : List Nat := {[1 << 13 | sum(1 << i for i in c) for c in CL]}

/-- 7 bits for each of the 91 paths with at most two steps: its colour, for each set of relations -/
def colourTab : List Nat := [{", ".join(pack(colours(c), 7) for c in CL)}]

/-- for each set and each `d < 10` the colours of the neighbour `d` and of the 8 paths through it, as bits -/
def dMask : List (List Nat) := [{", ".join("[" + ", ".join(hex(sum(1 << i for i in {c[d], *c[11+8*d:19+8*d]})) for d in range(10)) + "]" for c in map(colours, CL))}]

end OrderFive
''')
for ks in ((0, 1, 2, 3), (4, 5, 6, 7), (8, 9, 10)):
    open(f'{OUT}/Checked/Colour{ks[0]}.lean', 'w').write(f'''import OrderFive.Colour

/-! The check of the colours for the sets number {' '.join(map(str, ks))}. -/

set_option maxRecDepth 100000

namespace OrderFive

''' + '\n'.join(f'theorem set{k}_ok : setOk {k} = true := by decide +kernel\n' for k in ks) + '\nend OrderFive\n')
