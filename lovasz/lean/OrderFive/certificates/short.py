#!/usr/bin/env python3
"""The relations with 3 or 4 letters a, and pairs of them: excluded, finite or open.
Usage: python3 short.py BIN OUT, as groups.py. Writes OUT/Checked/Short{1..4}.lean, ShortFinite.lean, ShortPairs.lean."""
import itertools, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from dihedral import *
BIN, OUT = sys.argv[1:3]; H = os.path.dirname(os.path.abspath(__file__))
C = open(H + '/../../../order5/out/cycles.txt').read().split('\n')
R = {k: C[4 * (k - 1) + 1].replace(';', ' ').split() for k in range(1, 27)}
lst = lambda w: '[' + ', '.join(str('abc'.index(x)) for x in w) + ']'
def gen(s):
    for lim in ('2000', '8000', '60000'):
        r = subprocess.run([BIN + '/gen', lim, 'e'], input=s + '\n', capture_output=True, text=True, check=True).stdout.strip()
        if r != 'FAIL': break
    return r
def par(f, xs):
    with ThreadPoolExecutor(4) as ex: return list(ex.map(f, xs))
FIN = {(3,6,4): 1, (2,3,2,3): 2, (2,3,8,9): 11, (2,4,9,3): 1, (2,6,4,8): 9, (2,7,2,7): 5, (2,7,8,5): 3, (2,8,4,6): 4, (3,4,3,4): 2,
  (4,5,6,7): 7, (4,7,4,7): 5, (5,7,9,7): 1, (5,9,5,9): 9}
FP = {(0,11): 14, (1,4): 16, (2,3): 18, (2,4): 19, (2,6): 20, (2,7): 19, (3,4): 18, (3,7): 18}
head = lambda imp, doc: ''.join(f'import {i}\n' for i in imp) + f'\n/-! {doc} Written by `certificates/make.sh`. -/\n\nset_option maxRecDepth 100000\n\nnamespace OrderFive\n\nopen OrderSix\n\n'
write = lambda f, s: open(f'{OUT}/Checked/{f}.lean', 'w').write(s + 'end OrderFive\n')
ex = [c for c in T3 + T4 if c not in OPEN and c not in FIN]
cs = par(lambda c: gen(word(c)), ex); assert 'FAIL' not in cs
for i in range(4):
    s = head(['OrderFive.Relations'], 'Relations with 3 or 4 letters `a` that are excluded.')
    s += f'def ex{i+1} : List ℕ := {[num(c) for c in ex[i::4]]}\n\n'
    s += f'theorem ex{i+1}_ok : ∃ cs, runN ex{i+1} cs = true := ⟨[\n' + ',\n'.join(cs[i::4]) + '], by decide +kernel⟩\n\n'
    write(f'Short{i+1}', s)
def finite(name, rels, k):
    """from the relations `rels` (numbers) to the cycle in group k"""
    W = [word(c) for c in rels]; out = ''; L = '[' + ', '.join(f'cyc (dig {num(c)})' for c in rels) + ']'
    for n, r in enumerate(R[k]):
        c = gen(' , '.join(W) + ' > ' + r); assert c != 'FAIL'
        out += f'theorem {name}_{n} : check (base 5 5 ++ {L}) {lst(r)} {c} = true := by decide +kernel\n'
    X = '' if k in (7, 11, 24) else 'X '
    return out, f'''cycle_{k} O {X}hgen fun v hv => by
    simp only [R{k}, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with {' | '.join(['rfl'] * len(R[k]))}
''' + '\n'.join(f'    · exact derive O hR {name}_{n}' for n in range(len(R[k]))) + '\n'
VAR = '''universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} (O : Ok a b c 5 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
  (hgen : Subgroup.closure {a, b, c} = ⊤)
include O X hgen

'''
def block(items):
    r = par(lambda t: finite(*t), items); out = ''.join(o for o, _ in r) + '\n' + VAR
    for (name, rels, k), (_, p) in zip(items, r):
        L = '[' + ', '.join(f'cyc (dig {num(c)})' for c in rels) + ']'
        out += f'theorem {name} (hR : ∀ v ∈ ({L} : List (List ℕ)), ev a b c v = 1) : HC a b c :=\n  {p}\n'
    return out
f = [(f'fin{num(c)}', [c], k) for c, k in FIN.items()]
s = head(['OrderFive.Relations'] + [f'OrderFive.Checked.G{k}' for k in sorted(set(FIN.values()))], 'Relations with 4 or 3 letters `a` that lead to a finite group.')
s += block(f) + f'''def fins : List ℕ := {[num(c) for c in FIN]}

theorem fins_ok {{n : ℕ}} (hn : n ∈ fins) (h : ev a b c (cyc (dig n)) = 1) : HC a b c := by
  simp only [fins, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with {' | '.join(['rfl'] * len(FIN))}
''' + '\n'.join(f'  · exact {n} O X hgen (by simpa using h)' for n, _, _ in f) + '\n\n'
write('ShortFinite', s)
f = [(f'pair{i}_{j}', [OPEN[i], OPEN[j]], k) for (i, j), k in FP.items()]
pr = [p for p in itertools.combinations(range(13), 2) if p not in FP and p not in OPAIR]
cs = par(lambda p: gen(word(OPEN[p[0]]) + ' , ' + word(OPEN[p[1]])), pr); print([p for p, c in zip(pr, cs) if c == 'FAIL'], sum(map(len, cs)))
s = head(['OrderFive.Relations'] + [f'OrderFive.Checked.G{k}' for k in sorted(set(FP.values()))], 'Pairs of the 13 open relations.')
s += f'def opens : List ℕ := {[num(c) for c in OPEN]}\n\ndef exPairs : List (ℕ × ℕ) := {[(num(OPEN[i]), num(OPEN[j])) for i, j in pr]}\n\n'
s += 'theorem exPairs_ok : ∃ cs, runP exPairs cs = true := ⟨[\n' + ',\n'.join(cs) + '], by decide +kernel⟩\n\n' + block(f)
s += f'''def finPairs : List (ℕ × ℕ) := {[(num(OPEN[i]), num(OPEN[j])) for i, j in FP]}

theorem finPairs_ok {{p : ℕ × ℕ}} (hn : p ∈ finPairs) (h : ev a b c (cyc (dig p.1)) = 1) (h' : ev a b c (cyc (dig p.2)) = 1) :
    HC a b c := by
  simp only [finPairs, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with {' | '.join(['rfl'] * len(FP))}
''' + '\n'.join(f'  · exact {n} O X hgen (by simpa using ⟨h, h\'⟩)' for n, _, _ in f) + '\n\n'
write('ShortPairs', s)
