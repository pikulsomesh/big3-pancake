#!/usr/bin/env python3
"""Checked/Fin_*.lean for finite groups through the quotient by a normal loop.  Usage: python3 finq.py BIN OUT NAME [NAME ...]"""
import random
import numpy as np
import fin as FM
from fin import *
from compact import compact, split_runs

inv = lambda p: np.argsort(p)
def per(P, zs, top=16):
    """closed walks u^k for the quotient by the elements zs that are not closed in the group"""
    ab = {y: P[0][P['abc'.index(y)]] for y in 'bc'}; I = np.arange(len(P[0])); L = []; st = [('b', ab['b'])]; keys = {tuple(z[:3]) for z in zs}
    lab = np.minimum.reduce([I] + zs)
    def dist(x):
        o, p = [], 0
        for y in reversed(x): p = ab[y][p]; o.append(lab[p])
        return len(set(o)) == len(x)
    while st:
        nx = []
        for u, p in st:
            if u[-1] == 'c':
                q = I
                for k in range(1, 15):
                    q = p[q]
                    if k * len(u) > 60 or (q[:3] == I[:3]).all(): break
                    if k * len(u) % 2 == 0 and tuple(q[:3]) in keys and any((q == z).all() for z in zs) and dist(u * k): L.append(u * k); break
            if len(u) < top: nx += [(u + y, p[ab[y]]) for y in 'bc' if not (y == 'b' == u[-1])]
        st = nx
    return sorted(L, key=len)
def short(P, z, R):
    """a short word for the element z or its inverse, for which the quotient has a small table"""
    T = np.stack(P, 1).tolist(); S = (0, T[0][0]); x = (int(z[0]), int(z[S[1]])); mv = lambda e, g: (T[e[0]][g], T[e[1]][g]); d = {x: 0}; o = [x]
    for y in o:
        for g in range(3):
            u = mv(y, g)
            if u not in d: d[u] = d[y] + 1; o.append(u)
        if S in d and d[y] > d[S] + 4: break
    out = []
    def go(y, u, m):
        if len(out) > 3000: return
        if m == 0:
            if y == x: out.append(u)
            return
        for g in range(3):
            v = mv(y, g)
            if d.get(v, 99) < m and not (u and u[-1] == 'abc'[g]): go(v, u + 'abc'[g], m - 1)
    for m in (d[S], d[S] + 2): go(S, '', m)
    def size(u):
        try: return sum(map(int, subprocess.run([BIN + '/table', '7', '7', 'b,c'] + R + [u], capture_output=True, text=True, timeout=5).stdout.split('\n')[2].split()[2:]))
        except (subprocess.TimeoutExpired, ValueError, IndexError): return 10 ** 9
    return min(out[:20] + out[-20:], key=size)
def finq(name, R, out):
    D = FM.tab(R); N = int(D[0]); t = np.array(list(map(int, D[7].split()))); P = [t[i::3] for i in range(3)]; I = np.arange(N)
    def perm(w):
        p = I
        for c in w: p = P['abc'.index(c)][p]
        return p
    def order(p):
        k, q = 1, p
        while not (q == I).all(): q = p[q]; k += 1
        return k
    geo(P, None); rnd = random.Random(1); Z = {}
    for _ in range(3000):           # central elements, or elements that generate a normal subgroup
        w = ''.join(rnd.choice('abc') for _ in range(rnd.randrange(6, 24))); p = perm(w); k = order(p)
        for d in range(1, k):
            if k % d == 0 and k // d in (2, 3, 4, 5, 7):
                q = I
                for _ in range(d): q = p[q]
                if all((lambda r: (r == q).all() or (r == inv(q)).all())(P[g][q[P[g]]]) for g in range(3)): Z.setdefault(k // d, w * d)
        if Z and _ > 300: break
    zz = len(Z); print(name, N, {k: len(w) for k, w in Z.items()}, flush=True)
    for o in sorted(Z, reverse=True):
        zw = short(P, perm(Z[o]), R); print(' short word', zw, flush=True); R2 = R + [zw]; D2 = FM.tab(R2); N2 = int(D2[0]); tf = f'/tmp/finq_{name}.txt'; open(tf, 'w').write(f'{N2}\n' + D2[7])
        z = perm(Z[o]); zs = [z]
        while not (P[0][P[0]] == zs[-1]).all(): zs.append(z[zs[-1]])
        L = per(P, zs[:-1])
        print(' quotient', N2, 'loops', len(L), L[:3], flush=True)
        for xs in L[:40]:
            zi = zw if (perm(''.join('a' + y for y in xs) + zw) == I).all() else zw[::-1]
            if one(name, R, xs, zi, tf, N2, out): return
    print(name, 'NONE', flush=True)
GEO = {}
def geo(P, z):
    """shortest words for all elements, as images of two cosets"""
    T = np.stack(P, 1).tolist(); S = (0, T[0][0]); d = {S: ''}; o = [S]
    for y in o:
        for g in range(3):
            u = (T[y[0]][g], T[y[1]][g])
            if u not in d: d[u] = d[y] + 'abc'[g]; o.append(u)
    GEO.update(T=T, S=S, d=d)
def GEO_ev(w):
    x = GEO['S']
    for c in w: x = (GEO['T'][x[0]]['abc'.index(c)], GEO['T'][x[1]]['abc'.index(c)])
    return x
def data(nm, D):
    """a table as a Lean term"""
    N, q = int(D[0]), int(D[1]); t = list(map(int, D[7].split())); r, b, nd, ns = map(int, D[2].split()); TT, S, rho, _ = (int(x, 16) for x in D[3:7])
    recs, s = records(S, b, ns); k = 0; rows = []; nf = nd + ns
    for i in range(3 * N):
        n = 1 + s[k]; rows.append(s[k:k + n]); k += n
    return f"""def {nm} : Data := ⟨⟨{r}, {b}, {nd}, {nf}, {fields([TT >> ((2 * r + 2) * i) & ((1 << (2 * r + 2)) - 1) for i in range(nf)], 2 * r + 2)},
  {blocks(recs, b)}⟩, {blocks(rows, b)}, {N}, {q}, {fields([rho >> (r * i) & ((1 << r) - 1) for i in range(N)], r)}, {fields(t, q)}⟩"""
OKT = """open Facts in
theorem {T}_ok : {T}.Ok (OrderSix.base 7 7 ++ {R}) [[1], [2]] :=
  have h1 : all {T}.defOk {T}.nd 0 = true := by decide +kernel
  have h2 : all ({T}.stepsOk (OrderSix.base 7 7 ++ {R}) [[1], [2]]) (({T}.nf - {T}.nd + 31) / 32) 0 = true := by decide +kernel
  have h3 : all {T}.rowsOk ((3 * {T}.N + 31) / 32) 0 = true := by decide +kernel
  have h4 : all {T}.invOk {T}.N 0 = true := by decide +kernel
  ⟨⟨all_of h1, all_of h2⟩, by decide +kernel, all_of h3, all_of h4⟩
"""
def one(name, R, xs, zw, tf, N2, out):
    w = ''.join('a' + y for y in xs); D = FM.tab(R + [zw]); N, q = int(D[0]), int(D[1])
    if N != N2: print('  size', N); return
    t = list(map(int, D[7].split())); open(tf + 'x', 'w').write(f'{N}\n' + ' '.join(map(str, t)))
    for seed in range(1, 50):
        F = subprocess.run([BIN + '/forest', tf + 'x', xs.translate(str.maketrans('bc', '12')), str(seed)], capture_output=True, text=True)
        if F.returncode == 0: break
    else: print('  no forest', F.stdout[:20]); return
    F = F.stdout.split(); assert 2 * len(F) + len(xs) == N
    con = [int(GEO_ev(x + zw + x) == GEO_ev(zw)) for x in 'abc']
    for x, t_ in zip('abc', con): assert GEO_ev(x + zw + x + (zw[::-1] if t_ else zw)) == GEO['S']
    assert GEO_ev(w + zw) == GEO['S']
    T = [t[3 * i:3 * i + 3] for i in range(N)]
    f = lambda w, x=0: x if not w else f(w[1:], T[x]['abc'.index(w[0])])
    word = {0: ''}; o = [0]
    for x in o:
        for g in range(3):
            if T[x][g] not in word: word[T[x][g]] = word[x] + 'abc'[g]; o.append(T[x][g])
    reps, got = [], {0}
    for x in o:
        if x not in got: reps.append(word[x]); got |= {f(dw(y), x) for y in range(14)}
    Rw = R + [zw]; L = [v for r0 in reps for v in (r0 + dw(y)[::-1] for y in range(14)) if len(v) % 2 == 0]
    cs = many(lambda v: FM.cert(Rw, v), L)
    if None in cs: print('  exceptions', sum(c is None for c in cs)); return
    ov = many(lambda p: FM.cert(Rw + ['a' + dw(p[0]) + 'a' + dw(p[1])], None, 'bc', 'e'), [(x, y) for x in range(1, 14) for y in range(1, 14) if (x + y) % 2 == 0])
    if None in ov: print('  overlap'); return
    print(' ', name, 'quotient', N, 'loop', xs, 'reps', len(reps), flush=True)
    lst = lambda L: '[' + ', '.join(str(code(w)) for w in L) + ']'; RL = lambda R: '[' + ',\n  '.join(num(w) for w in R) + ']'
    def ed(g): A, n, S, _ = parts(g); return f'⟨{A}, {n}, {S}⟩'
    out.append(f'''def Fin_{name}_R : List (List ℕ) := {RL(R)}
/-- the closed walk -/
def Fin_{name}_xs : List ℕ := {num(xs)}
/-- a short word for the same element -/
def Fin_{name}_z : List ℕ := {num(zw)}
{data(f'Fin_{name}_T', D)}
{data(f'Fin_{name}_G', FM.tab(R))}
def Fin_{name}_S : List ℕ := {lst(F)}
def Fin_{name}_reps : List ℕ := {lst(reps)}

{OKT.format(T=f'Fin_{name}_T', R=f'(Fin_{name}_R ++ [Fin_{name}_z])')}
{OKT.format(T=f'Fin_{name}_G', R=f'Fin_{name}_R')}
theorem Fin_{name}_rep : ∃ cs, runL 7 7 (Fin_{name}_R ++ [Fin_{name}_z]) (((repW Fin_{name}_reps).filter (okP [])).map fun w => [w]) cs = true := ⟨[
''' + ',\n'.join(cd(c) for c in cs) + f'''], by decide +kernel⟩

theorem Fin_{name}_ov : ∃ cs, bcL (Fin_{name}_R ++ [Fin_{name}_z]) ovA cs = true := ⟨[
''' + ',\n'.join(ed(c) for c in ov) + f'''], by decide +kernel⟩

theorem Fin_{name} {{G : Type u}} [Group G] [Fintype G] [DecidableEq G] {{a b c : G}} {{χ : G →* ℤˣ}} (O : OkS a b c 7 7) (O' : OkS b a c 7 7)
    (L : HardCase.Loop a b c χ) (hR : ∀ v ∈ Fin_{name}_R, OrderSix.ev a b c v = 1) : HC a b c := by
  obtain ⟨cs, hcs⟩ := Fin_{name}_ov
  have tr : ∀ {{w : List ℕ}}, trivB Fin_{name}_G w = true → OrderSix.ev a b c w = 1 := fun h => tab_triv O Fin_{name}_G_ok hR h
  exact quot_side_short O O' L ⟨{str(bool(con[0])).lower()}, tr (by decide +kernel)⟩ ⟨{str(bool(con[1])).lower()}, tr (by decide +kernel)⟩
    ⟨{str(bool(con[2])).lower()}, tr (by decide +kernel)⟩ (tr (by decide +kernel)) hcs Fin_{name}_T_ok (xs := Fin_{name}_xs) (S := Fin_{name}_S) (reps := Fin_{name}_reps)
    (by decide +kernel) (by decide +kernel) Fin_{name}_rep hR
''')
    return True
if __name__ == "__main__":
    BIN, OUT = sys.argv[1:3]; GEN[0] = BIN + '/gen'; FM.BIN = BIN
    for n in sys.argv[3:]:
        R = FM.MORE[n] if n in FM.MORE else [cyc(int(x)) for x in n.split('_')]
        out = []; finq(n, R, out)
        if out: open(f'{OUT}/Checked/Fin{n}.lean', 'w').write(compact(split_runs('''import OrderFiveSeven.QuotDer

/-! A closed walk that generates a normal subgroup of a finite group, and tables for the quotient. Written by `certificates/finq.py`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OrderFiveSeven

universe u

open OrderFive

''' + '\n'.join(out) + '\nend OrderFiveSeven\n')))
