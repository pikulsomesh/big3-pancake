#!/usr/bin/env python3
"""Large tables for the words of the loop that are left over. Usage: python3 power.py BIN OUT [files], as groups.py.
Writes OUT/Data/Power{A..F}.lean and OUT/Checked/Power{A..F}.lean, or only the given ones of these. The words are those of Power.lean."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
BIN, OUT = sys.argv[1:3]; H = os.path.dirname(os.path.abspath(__file__))
PL = '''abcbcbacacbc bcacabcbca abcbcacabcbc bcbacacbca bcbabcba bcbcbcabca abcbcacabc bacacbca bcbcbcbacbca bcbcbacbcb
abcbcbacabcbca abcbcbabcbca abcbcacbca bcbacacabcbc abcbacabca bcbacabcbc'''.split()
R2, R5, R9 = 'abcabcbabcabcb', 'abcabcbcbcbabcabcbcbcb', 'abcabcbcbcabcbcabcbcbcbc'
rev = lambda w: w[::-1]
comm = lambda u, v: u + v + rev(u) + rev(v)
tpow = lambda neg, k: ('caba' if neg else 'abac') * k
inv2 = lambda w: ['c' + w + 'c' + w, 'aba' + w + 'aba' + w]
x0 = 'bcacbcacb'; t = 'abac'
g = lambda r: 'bcbca' if r == 12 else 'acbcb'
con = lambda v, y, z: comm(v + y + rev(v) + z, t)
six = lambda v: [con(v, x0 + 'c', ''), con(v, 'c', 'c'), con(v, 'aba', 'aba')]
s = lambda r: PL[r] + 'caba'
z = lambda r: s(r) * 2
rel1 = lambda r: inv2(PL[r]) + six(g(r)) + (six(rev(g(r))) if r == 12 else [])
rel2 = lambda r: rel1(r) + [comm(z(r), g(r)), comm(z(r), x0)]
rel3 = lambda r: inv2(PL[r]) + [z(r), comm(s(r), g(r)), comm(s(r), x0)]
B = {True: 'true', False: 'false'}
lst = lambda w: '[' + ', '.join(str('abc'.index(x)) for x in w) + ']'
A, C, D = [], [], []             # name, e or d, relations, their Lean term, target, its Lean term
for r in range(10): A.append((f'place{r}', 'e', inv2(PL[r]), f'invRel (places.getD {r} [])', *((R2, 'R2.getD 0 []') if r < 6 else (R5, 'R5.getD 0 []'))))
def powers(r, lead):
    l = [(f'tenth{r}', 'd', inv2(PL[r]), f'invRel (places.getD {r} [])', tpow(False, 10), 'tpow false 10')]
    for n in range(-5, 5):       # p = t^n
        neg, k = n >= 0, abs(n)
        l.append((f'pow{r}_{B[neg]}{k}', 'e' if n in lead else 'd', [PL[r] + tpow(neg, k)], f'powW {r} {B[neg]} {k}', *((R9, 'R9.getD 0 []') if n in lead else (None, None))))
    return l
for r in (12, 13):
    D += [(f'xt{r}', 'e', inv2(PL[r]), f'invRel (places.getD {r} [])', x0 + t + rev(x0) + t, 'xtW'),
          (f'gp{r}', 'e', inv2(PL[r]), f'invRel (places.getD {r} [])', g(r) + PL[r] + rev(g(r)) + t, f'gpW {r}'),
          (f'fourth{r}', 'd', rel1(r), f'rel1 {r}', z(r) * 2, f'zW {r} ++ zW {r}'),
          (f'second{r}', 'd', rel2(r), f'rel2 {r}', z(r), f'zW {r}'),
          (f'last{r}', 'd', rel3(r), f'rel3 {r}', None, None)]
# the outside stays connected if W3 is a power of t
E, F = [], []
W3 = 'invRel (places.getD 14 [])'
for i, q in enumerate(('abcacbcbcbcacabcbc' + PL[14], 'abcbcacbcbcbacbcbcacbacbcbcbcbabcb' + t)): E.append((f'q{i+1}', 'e', inv2(PL[14]), W3, q, f'q{i+1}W'))
for i, (l, w) in enumerate(((E, 'abcbcacbcbcba'), (F, 'abcbcacbcbcbacbcbca'))):
    for e in range(10): l.append((f'far{i}_{e}', 'd', inv2(PL[14]) + inv2(w + 'bc' * (e // 2) + 'ba'[1 - e % 2]), f'relW {i} {e}', None, None))
def gen(j):
    for lim in ('4000', '60000'):
        r = subprocess.run([BIN + '/gen', lim, j[1]], input=' , '.join(j[2]) + (f' > {j[4]}' if j[4] else '') + '\n', capture_output=True, text=True, check=True).stdout.strip()
        if r != 'FAIL': return r
    raise SystemExit(j[0])
for f, jobs in {'A': A, 'B': powers(10, (-1, 4)), 'C': powers(11, (2, -3)), 'D': D, 'E': E, 'F': F}.items():
    if sys.argv[3:] and f not in sys.argv[3:]: continue
    with ThreadPoolExecutor(4) as ex: cs = list(ex.map(gen, jobs))
    open(f'{OUT}/Data/Power{f}.lean', 'w').write(subprocess.run(['python3', H + '/big.py', 'words', f'pow{f}'], input='\n'.join(cs) + '\n', capture_output=True, text=True, check=True).stdout)
    out = f'''import OrderFive.Data.Power{f}
import OrderFive.Power
{"import OrderFive.Checked.G2" + chr(10) + "import OrderFive.Checked.G5" + chr(10) if f == "A" else "import OrderFive.Checked.G9" + chr(10) if f in "BC" else "import OrderFive.Far" + chr(10) if f in "EF" else ""}
/-! Large tables for the words of the loop that are left over. Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

namespace OrderFive

universe u

open OrderSix

variable {{G : Type u}} [Group G] {{a b c : G}} (O : Ok a b c 5 5)
include O

'''
    for i, (name, m, _, R, w, W) in enumerate(jobs):
        d = f'pow{f}{i}'
        res, lem = (f'ev a b c ({W}) = 1', 'big_elem O') if m == 'e' else (f'ev a b c ({W}) ∈ Subgroup.closure {{b, c}}', 'big_coset O') if w else ('False', f'big_false O (y := {d}_y) (by decide +kernel)')
        out += f'theorem {name} (hR : ∀ v ∈ {R}, ev a b c v = 1) : {res} :=\n  {lem} (A := {d}) (n := {d}_n) (S := {d}_S) (by decide +kernel) hR\n\n'
    open(f'{OUT}/Checked/Power{f}.lean', 'w').write(out + 'end OrderFive\n')
