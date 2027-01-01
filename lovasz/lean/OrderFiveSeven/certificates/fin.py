#!/usr/bin/env python3
"""Checked/Fin_*.lean: tables, loops and forests for finite groups given by relations.  Usage: python3 fin.py BIN OUT NAME [NAME ...]
A name is a list of relations of Checked/Short77.lean, as in 819_1911, or a name in MORE."""
import os, subprocess, sys
from certs import *
from compact import compact, split_runs
dw = lambda y: 'bc' * (y // 2) + 'b' * (y % 2)
def digits(n):
    s = '%x' % n; return tuple(int(x, 16) for x in s.zfill(3 if len(s) < 4 else 4))
cyc = lambda n: W(digits(n))
num = lambda w: '[' + ', '.join(str('abc'.index(x)) for x in w) + ']'
code = lambda w: sum(('abc'.index(x) + 1) << (2 * i) for i, x in enumerate(w))
LIMS = (3000, 30000, 300000)
# a word that is a power of abac and a relation: the relations itemR of Impossible.lean
MORE = {
    'I14': ['cabcbcbabcbcacabcbcbabcbca', 'abaabcbcbabcbcaabaabcbcbabcbca', 'abcbcbabcbcaabacacbcbabcbcbacaba', 'abcabcbcbcbcbcabcbcabcbcbcbcbcbc'],
    'I38': ['cabcbcbcacbcbcacabcbcbcacbcbca', 'abaabcbcbcacbcbcaabaabcbcbcacbcbca', 'abcbcbcacbcbcaabacacbcbcacbcbcbacaba', 'abcbcbabcbcbcbabcbcbabcbcbcb'],
    'I41': ['cabcbcbcacbcbcacabcbcbcacbcbca', 'abaabcbcbcacbcbcaabaabcbcbcacbcbca', 'abcbcbcacbcbcaabacacbcbcacbcbcbacaba', 'abcbcbcbabcbcbcbcbabcbcbcbabcbcbcbcb', 'acbcbcbacbcbcbacbcbcbacbcbcbacbcbcbacbcbcb', 'abcbcbcabcbcbcabcbcbcabcbcbcabcbcbcabcbcbc', 'acbcbacbcbacbcbacbcbacbcbacbcb', 'abcbcbacbacacabcbcbacbacac', 'abcbcabcbcabcbcabcbcabcbcabcbc', 'abcabcbcbacacabcabcbcbacac', 'acbcacbcacbcbacbcacbcacbcb', 'abcbcacbcacbcabcbcacbcacbc', 'abcbcabcbcbacabcbcabcbcbac', 'abcbcbacbcbacabcbcbacbcbac'],
    'I45': ['cabcbcbcbabcbcbcacabcbcbcbabcbcbca', 'abaabcbcbcbabcbcbcaabaabcbcbcbabcbcbca', 'abcbcbcbabcbcbcaabacacbcbcbabcbcbcbacaba', 'abcabcabcabc', 'abcabcabcbcabcabcabcbc', 'abcbacbacbacabcbacbacbacabcbacbacbac', 'acacbacbacbacacbacbacb', 'acbacbacbcbacbacbacbcb', 'abcabcbacabcabcbac', 'abcbacabcbacabcbac'],
    'I47': ['cabcbcbcbabcbcbcacabcbcbcbabcbcbca', 'abaabcbcbcbabcbcbcaabaabcbcbcbabcbcbca', 'abcbcbcbabcbcbcaabacacbcbcbabcbcbcbacaba', 'abcbcabcbcbcbcbcabcbcabcbcbcbcbc'],
    'I50': ['cabcbcbcbabcbcbcacabcbcbcbabcbcbca', 'abaabcbcbcbabcbcbcaabaabcbcbcbabcbcbca', 'abcbcbcbabcbcbcaabacacbcbcbabcbcbcbacaba', 'abcbcbcbcbabcbcbcbcbabcbcbcbcb']}
def tab(R):
    D = subprocess.run([BIN + '/table', '7', '7', 'b,c'] + R, capture_output=True, text=True).stdout.split('\n')
    return D
def size(R):
    try: return int(tab(R)[0])
    except ValueError: return -1
def cert(R, w, target=None, mode='d'):
    for l in LIMS:
        try: return gen(7, 7, R + [w] if w else R, target, mode, l)
        except AssertionError: pass
def elem(R, v): A, n, S, _ = parts(cert(R, None, v, 'e')); return f'⟨{A}, {n}, {S}⟩'
def fin(name, R, out):
    """writes the theorem for the group with the relations R; returns nothing"""
    D = tab(R); N, q = int(D[0]), int(D[1]); r, b, nd, ns = map(int, D[2].split()); TT, S, rho, _ = (int(x, 16) for x in D[3:7])
    t = list(map(int, D[7].split())); recs, s = records(S, b, ns); k = 0; rows = []
    for i in range(3 * N):
        n = 1 + s[k]; rows.append(s[k:k + n]); k += n
    T = [t[3 * i:3 * i + 3] for i in range(N)]
    f = lambda w, x=0: x if not w else f(w[1:], T[x]['abc'.index(w[0])])
    tf = f'/tmp/fin_{name}.txt'; open(tf, 'w').write(f'{N}\n' + ' '.join(map(str, t)))
    xs = subprocess.run([BIN + '/loops', tf, '4' if N % 2 == 0 else '5', '45', '1'], capture_output=True, text=True).stdout.split()[0]
    for seed in range(1, 50):
        F = subprocess.run([BIN + '/forest', tf, xs.translate(str.maketrans('bc', '12')), str(seed)], capture_output=True, text=True)
        if F.returncode == 0: break
    F = F.stdout.split(); assert 2 * len(F) + len(xs) == N
    word = {0: ''}; o = [0]
    for x in o:
        for g in range(3):
            if T[x][g] not in word: word[T[x][g]] = word[x] + 'abc'[g]; o.append(T[x][g])
    reps, got = [], {0}
    for x in o:
        if x not in got: reps.append(word[x]); got |= {f(dw(y), x) for y in range(14)}
    L = [w for r0 in reps for w in (r0 + dw(y)[::-1] for y in range(14)) if len(w) % 2 == 0]
    cs = many(lambda w: cert(R, w), L); X = [w for w, c in zip(L, cs) if not c]; cs = [cd(c) for c in cs if c]
    nf = nd + ns; lst = lambda L: '[' + ', '.join(str(code(w)) for w in L) + ']'
    # the exceptions: groups with one more relation
    X.sort(key=len); ch = []; cases = []; sz = [size(R + [x]) for x in X]; pre = ''
    for i in range(len(X)):
        j = next((j for j in ch if sz[j] == sz[i] and size(R + [X[i], X[j]]) == sz[i]), None)
        if j is None:
            ch.append(i); fin(f'{name}x{i}', R + [X[i]], out); cases.append(f'exact Fin_{name}x{i} O X3 hgen (rel_snoc hR e)')
        else:
            pre += f'theorem Fin_{name}_to{i} : ∃ C : ED, C.ok 7 7 (Fin_{name}_R ++ [{num(X[i])}]) {num(X[j])} = true := ⟨{elem(R + [X[i]], X[j])}, by decide +kernel⟩\n\n'
            cases.append(f'obtain ⟨C, hC⟩ := Fin_{name}_to{i}; exact Fin_{name}x{j} O X3 hgen (rel_snoc hR (big_elem O.toOk hC (rel_snoc hR e)))')
    print(name, 'points', N, 'facts', nf, 'loop', xs, 'reps', len(reps), 'exceptions', list(zip(X, sz)), flush=True)
    RL = lambda R: '[' + ',\n  '.join(num(w) for w in R) + ']'
    out.append(f'''def Fin_{name}_R : List (List ℕ) := {RL(R)}
def Fin_{name}_T : Data := ⟨⟨{r}, {b}, {nd}, {nf}, {fields([TT >> ((2 * r + 2) * i) & ((1 << (2 * r + 2)) - 1) for i in range(nf)], 2 * r + 2)},
  {blocks(recs, b)}⟩, {blocks(rows, b)}, {N}, {q}, {fields([rho >> (r * i) & ((1 << r) - 1) for i in range(N)], r)}, {fields(t, q)}⟩
def Fin_{name}_S : List ℕ := {lst(F)}
def Fin_{name}_reps : List ℕ := {lst(reps)}

open Facts in
theorem Fin_{name}_ok : Fin_{name}_T.Ok (OrderSix.base 7 7 ++ Fin_{name}_R) [[1], [2]] :=
  have h1 : all Fin_{name}_T.defOk Fin_{name}_T.nd 0 = true := by decide +kernel
  have h2 : all (Fin_{name}_T.stepsOk (OrderSix.base 7 7 ++ Fin_{name}_R) [[1], [2]]) ((Fin_{name}_T.nf - Fin_{name}_T.nd + 31) / 32) 0 = true := by decide +kernel
  have h3 : all Fin_{name}_T.rowsOk ((3 * Fin_{name}_T.N + 31) / 32) 0 = true := by decide +kernel
  have h4 : all Fin_{name}_T.invOk Fin_{name}_T.N 0 = true := by decide +kernel
  ⟨⟨all_of h1, all_of h2⟩, by decide +kernel, all_of h3, all_of h4⟩

theorem Fin_{name}_rep : ∃ cs, runL 7 7 Fin_{name}_R (((repW Fin_{name}_reps).filter (okP {RL(X)})).map fun w => [w]) cs = true := ⟨[
''' + ',\n'.join(cs) + f'''], by decide +kernel⟩

{pre}theorem Fin_{name} {{G : Type u}} [Group G] [Fintype G] [DecidableEq G] {{a b c : G}} {{χ : G →* ℤˣ}} (O : OkS a b c 7 7)
    (X3 : OrderSix.Odd3 χ a b c) (hgen : Subgroup.closure {{a, b, c}} = ⊤) (hR : ∀ v ∈ Fin_{name}_R, OrderSix.ev a b c v = 1) : HC a b c := by
  rcases fin_side O X3 hgen (xs := {num(xs)}) (S := Fin_{name}_S) Fin_{name}_ok (by decide +kernel) (by decide +kernel) Fin_{name}_rep hR with h | ⟨x, hx, e⟩
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
''' + (f'    rcases hx with {" | ".join(["rfl"] * len(X))}\n' + ''.join(f'    · {c}\n' for c in cases) if X else ''))
def write(name):
    R = MORE[name] if name in MORE else [cyc(int(n)) for n in name.split('_')]
    out = []; fin(name, R, out)
    open(f'{OUT}/Checked/Fin{name}.lean', 'w').write(compact(split_runs('''import OrderFiveSeven.FinLoop

/-! Tables for the cosets of `⟨b, c⟩` in finite groups, and forests around closed walks. Written by `certificates/fin.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace OrderFiveSeven

universe u

open OrderFive

''' + '\n'.join(out) + '\nend OrderFiveSeven\n')))
if __name__ == '__main__':
    BIN, OUT = sys.argv[1:3]; GEN[0] = BIN + '/gen'
    for n in sys.argv[3:]: write(n)
