#!/usr/bin/env python3
"""The group with 24360 elements: writes Data/T29.lean and Checked/G29*.lean.
Usage: python3 group.py BIN OUT, where BIN has the programs `gen` and `table`, and OUT is the folder OrderFiveSeven."""
import os, subprocess, sys
BIN, OUT = sys.argv[1:3]
from certs import *
GEN[0] = BIN + '/gen'
T, G, P = 'abac', 'bcaca', 'abcbcacbca'
Q = {0: 'abcbcacbca', 4: 'bcbcacabcbcb'}
R = ['acbcbc' * 3, 'abcacbcbac' * 2, 'acbc' * 5, 'abcabcbacbc' * 2, 'abcbcacbcac' * 2]
u, v = 'acbcbacabc', 'bacabcacbc'
# a word of length 840 that runs once through the cosets of <t>, equal to t^11
H = open(os.path.dirname(os.path.abspath(__file__)) + '/word29.txt').read().strip()
swap = lambda w: w.translate(str.maketrans('ab', 'ba'))
comm = lambda p, q: p + q + p[::-1] + q[::-1]
rels = lambda w: ['c' + w + 'c' + w, 'aba' + w + 'aba' + w, comm(w, T)]
def cyc(w):                           # reduced, with different letters at the ends
    s = []
    for x in w:
        if s and s[-1] == x: s.pop()
        else: s.append(x)
    while len(s) > 1 and s[0] == s[-1]: s = s[1:-1]
    return ''.join(s)
lst = lambda w: '[' + ', '.join(str('abc'.index(x)) for x in w) + ']'
def ed(rels, target, mode, lim=150000):
    A, n, S, y = parts(gen(5, 7, rels, target, mode, lim)); return f'⟨⟨{A}, {n}, {S}⟩, by decide +kernel⟩'
def wrap(s, n=130):
    o, line = [], ''
    for x in s.split(' '):
        if line and len(line) + len(x) >= n: o.append(line); line = '  ' + x
        else: line = line + ' ' + x if line else x
    return '\n'.join(o + [line])
HEAD = '''import OrderFiveSeven.%s

/-! %s Written by `certificates/group.py`. -/

set_option maxRecDepth 100000

%snamespace OrderFiveSeven

'''
for k in (4, 0):
    q = swap(Q[k]); C = rels(P) + rels(q) + [comm(P, q)]
    con = G + q + G[::-1] + T if k == 4 else G + T + G[::-1] + q
    L = C + [r for h in (G, G[::-1]) for w in (T, P, q) for r in rels(h + w + h[::-1])]
    L = sorted({cyc(w) for w in L} - {''}, key=lambda w: (len(w), w))
    jobs = [('g', f'C.ok 5 7 (crossR [2] [{k}]) (gRel {k})', C, con, 'e'),
            ('0', f'C.okD 5 7 lead{k} r0', L, R[0], 'd'),
            ('1', f'C.ok 5 7 (r0 :: lead{k}) r1', [R[0]] + L, R[1], 'e'),
            ('4', f'C.ok 5 7 (r0 :: lead{k}) r4', [R[0]] + L, R[4], 'e'),
            ('2', f'C.okD 5 7 (r0 :: r1 :: r4 :: lead{k}) r2', [R[0], R[1], R[4]] + L, R[2], 'd')]
    cs = many(lambda j: ed(j[2], j[3], j[4]), jobs)
    s = HEAD % ('Group29', 'The relations of the group with 24360 elements follow from two words.', '')
    s += wrap(f'def lead{k} : List (List ℕ) := [' + ', '.join(lst(w).replace(' ', '') for w in L) + ']') + '\n\n'
    for (n, st, *_), c in zip(jobs, cs): s += f'theorem lead{k}_{n} : ∃ C : ED, {st} = true := {c}\n\n'
    s += f'theorem lead{k}_ok : Lead {k} :=\n  ⟨lead{k}_g, lead{k}, by decide +kernel, lead{k}_0, lead{k}_1, lead{k}_4, lead{k}_2⟩\n\nend OrderFiveSeven\n'
    open(f'{OUT}/Checked/Lead{k}.lean', 'w').write(s)
# the table for the cosets of <t>
D = subprocess.run([BIN + '/table', '5', '7', T] + R, capture_output=True, text=True).stdout.split('\n')
N, q = int(D[0]), int(D[1]); r, b, nd, ns = map(int, D[2].split()); TT, S, rho, _ = (int(x, 16) for x in D[3:7])
t = list(map(int, D[7].split())); recs, s = records(S, b, ns); k = 0; rows = []
for i in range(3 * N):
    n = 1 + s[k]; rows.append(s[k:k + n]); k += n
nf = nd + ns
open(f'{OUT}/Data/T29.lean', 'w').write((HEAD % ('Group29', f'The table for the cosets of `⟨abac⟩` in the group with 24360 elements: {N} rows.', 'noncomputable section\n\n')).replace('OrderFiveSeven.Group29', 'OrderFive.Big') + f'''open OrderFive

def T29_T : Tr := {fields([TT >> ((2 * r + 2) * i) & ((1 << (2 * r + 2)) - 1) for i in range(nf)], 2 * r + 2)}
def T29_S : Tr := {blocks(recs, b)}
def T29_P : Tr := {blocks(rows, b)}
def T29_rho : Tr := {fields([rho >> (r * i) & ((1 << r) - 1) for i in range(N)], r)}
def T29_tab : Tr := {fields(t, q)}
/-- the table -/
def T29 : Data := ⟨⟨{r}, {b}, {nd}, {nf}, T29_T, T29_S⟩, T29_P, {N}, {q}, T29_rho, T29_tab⟩

/-- a word that runs once through the rows -/
{wrap('def H29 : List ℕ := ' + lst(H))}

end OrderFiveSeven
''')
r4 = [R[0], R[1], R[2], R[4]]
E = [('r3D', 'C.okD 5 7 [r0, r1, r2, r4] r3', r4, R[3], 'd'), ('r3E', 'C.okD 5 7 [r0, r1, r2, r4] (0 :: (r3 ++ [0]))', r4, 'a' + R[3] + 'a', 'd'),
     ('t29', 'C.okD 5 7 rel29 (List.replicate 29 OrderFive.tw).flatten', R, T * 29, 'd'),
     ('val', 'C.okD 5 7 rel29 (H29 ++ (List.replicate 11 OrderFive.tw.reverse).flatten)', R, H + T[::-1] * 11, 'd'),
     ('uu', 'C.ok 5 7 rel29 (uW ++ uW)', R, u + u, 'e'), ('vv', 'C.ok 5 7 rel29 (vW ++ vW)', R, v + v, 'e'),
     ('uv', 'C.ok 5 7 rel29 (OrderFive.commW uW vW)', R, comm(u, v), 'e')]
cs = many(lambda j: ed(j[2], j[3], j[4], 30000), E)
ne = [cd(gen(5, 7, R + [w], None, 'd', 30000)) for w in (u, v, u + v[::-1])]
s = (HEAD % ('Group29', 'All checks for the group with 24360 elements.', '')).replace('import OrderFiveSeven.Group29\n', 'import OrderFiveSeven.Group29\nimport OrderFiveSeven.Data.T29\n')
for (n, st, *_), c in zip(E, cs): s += f'theorem g29_{n} : ∃ C : ED, {st} = true := {c}\n\n'
s += f'theorem g29_ne : ∃ cs, runL 5 7 rel29 [[uW], [vW], [uW ++ vW.reverse]] cs = true := ⟨[{", ".join(ne)}], by decide +kernel⟩\n'
s += '''
open OrderFive.Facts in
theorem g29_table : T29.Ok (OrderSix.base 5 7 ++ rel29) [OrderFive.tw] :=
  have h1 : all T29.defOk T29.nd 0 = true := by decide +kernel
  have h2 : all (T29.stepsOk (OrderSix.base 5 7 ++ rel29) [OrderFive.tw]) ((T29.nf - T29.nd + 31) / 32) 0 = true := by decide +kernel
  have h3 : all T29.rowsOk ((3 * T29.N + 31) / 32) 0 = true := by decide +kernel
  have h4 : all T29.invOk T29.N 0 = true := by decide +kernel
  ⟨⟨OrderFive.all_of h1, OrderFive.all_of h2⟩, by decide +kernel, OrderFive.all_of h3, OrderFive.all_of h4⟩

theorem g29_ok : Fin29 T29 H29 where
  ok := g29_table
  N := by decide +kernel
  len := by decide +kernel
  lt := by decide +kernel
  mask := by decide +kernel
  close := by decide +kernel
  r3D := g29_r3D
  r3E := g29_r3E
  t29 := g29_t29
  val := g29_val
  uu := g29_uu
  vv := g29_vv
  uv := g29_uv
  ne := g29_ne

end OrderFiveSeven
'''
open(f'{OUT}/Checked/G29.lean', 'w').write(s)
