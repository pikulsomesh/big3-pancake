#!/usr/bin/env python3
"""The paths between the exits of the loop (Links.lean), from the list links.txt, and the steps that join all exits.
Usage: python3 links.py BIN OUT, where BIN has the program `gen`, and OUT is the folder OrderFiveSeven.
Lines of links.txt: |ac| |bc|, the word that holds, a word of the other side or -, then: an exit s i (s = 1 for y), the
steps of the path, the exit at its end, and the exponents of abac and of the words in the power of abac between the ends."""
import re, sys
BIN, OUT = sys.argv[1:3]
from certs import *
from words import *
GEN[0] = BIN + '/gen'
HERE = os.path.dirname(os.path.abspath(__file__))
dw = lambda i: 'bc' * (i // 2) + 'b' * (i % 2)
exit_ = lambda s, i: 'a' * s + dw(i) + 'a'
lean = lambda b: 'true' if b else 'false'
def find(l, m, rs, target=None, mode='d', lims=(2000, 8000, 60000, 130000)):
    for lim in lims:
        try: return gen(l, m, rs, target, mode, lim)
        except AssertionError: pass
    return None
def tags(l, m):
    s = open(f'{OUT}/Data/Places{l}{m}.lean').read(); o = {}
    for x, u, v, t in re.findall(r'\| (\d|_), (\w+), (\w+) => \[([\d, \n]*)\]', s):
        o[3 if x == '_' and l == 7 else 2 if x == '_' else int(x), u == 'true', v == 'true'] = list(map(int, t.split(',')))
    return o
def steps(l, m, r, links):            # the steps of Stp that are allowed if the word r holds, in a good order
    tg = tags(l, m); X = [2] if l == 5 else [2, 3]
    ok = lambda s, i, x: all(tg[x, bool(s), v][2 * m * i + e] not in (1, r + 2) for v in (False, True) for e in range(2 * m))
    E = [((s, 2 * j), (s, 2 * j + 1), f'.B {lean(s)} {j}') for s in (0, 1) for j in range(1, m if s else m - 1)]
    E += [((s, 2 * j + 1), (s, 2 * j + 2), f'.C {lean(s)} {j}') for s in (0, 1) for j in range(1, m - 1 if s else m - 2)
          if all(ok(s, i, x) for i in (2 * j + 1, 2 * j + 2) for x in X)]
    F1 = ((1, 2 * m - 1), (1, 2), '.F1'); F2 = ((0, 2), (0, 2 * m - 3), '.F2')
    f1 = l == 5 or ok(1, 2 * m - 1, 2) and ok(1, 2, 2)
    f2 = all(ok(0, 2, x) for x in X) and (l == 5 or ok(0, 2 * m - 3, 2))
    def grow(E, start):
        R, o = {start}, []; go = True
        while go:
            go = False
            for x, y, n in E:
                if (x in R) != (y in R): R |= {x, y}; o.append(n); go = True
        return R, o
    A = E + ([F1] if f1 else []) + ([F2] if f2 else []) + [(k[0], k[1], f'.L {i}') for i, k in enumerate(links)]
    for line, end, f in ((1, (1, 2 * m - 1), f1), (0, (0, 2 * m - 3), f2)):
        R, S1 = grow([e for e in E if e[0][0] == line], (line, 2)); R2, S2 = grow(A, (line, 2))
        if f and end in R and len(R2) == 4 * m - 6: return line, S1, S2
    raise SystemExit(f'not connected {l} {m} {r}')
cases = {}
for L in open(HERE + '/links.txt'):
    if L[0] == '#': continue
    h, x, y, z = L.split('|'); l, m, r, k = h.split(); x = list(map(int, x.split()))
    cases.setdefault((int(l), int(m), int(r), k), []).append(((x[0], x[1]), tuple(map(int, y.split())), x[2:], list(map(int, z.split()))))
for (l, m, r, k), links in cases.items():
    P = W57 if l == 5 else W75; Q = [P[r]] + ([swap(W75[int(k)])] if k != '-' else [])
    R = rels(Q); Qn = f'(allW [{r}] [{k}])' if k != '-' else f'[words{l}{m}.getD {r} []]'
    name = f'{l}{m}_{r}' + (f'_{k}' if k != '-' else ''); th = []
    for i, ((s0, i0), (s1, i1), ds, ex) in enumerate(links):
        z = [(['abac'] + Q)[j] if e > 0 else (['abac'] + Q)[j][::-1] for j, e in enumerate(ex)]
        w = exit_(s0, i0); pts = []
        for d in ds: w += dw(d) + 'a'; pts.append(w)
        jobs = []
        for w1 in pts[:-1]:
            for e in range(2 * m): v = w1 + dw(e); jobs.append(R + rel(v + 'a' * (len(v) % 2)))
        zz = ''.join(p * abs(e) for p, e in zip(z, ex))
        tail = exit_(s1, i1)[::-1] + zz[::-1]; best = None
        for lim in (3000, 20000, 100000, 300000):
            es = [e for e in range(2 * m) if (len(w) + e + len(tail)) % 2 == 0]
            c = [(len(g), e, g) for e, g in zip(es, many(lambda e: find(l, m, R, w + dw(e) + tail, 'e', (lim,)), es)) if g]
            if c: best = min(c); break
        assert best, (name, i)
        A, n, S, _ = parts(best[2]); cs = many(lambda q: find(l, m, q), jobs); assert None not in cs, (name, i, [j for j, c in enumerate(cs) if not c])
        K = f'⟨{lean(s0)}, {i0}, {ds}, {lean(s1)}, {i1}, {best[1]}, [' + ', '.join(f'({j}, {lean(e < 0)}, {abs(e)})' for j, e in enumerate(ex)) + ']⟩'
        th.append((K, f'⟨{A}, {n}, {S}⟩', cs))
    line, S1, S2 = steps(l, m, r, links)
    s = f'''import OrderFiveSeven.OneSide
import OrderFiveSeven.Both

/-! The points outside the loop are connected, |ac| = {l}, |bc| = {m}, if the word number {r} holds{f' and the word number {k} of words75 for `b, a, c`' if k != '-' else ''}.
Written by `certificates/links.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

'''
    for i, (K, E, cs) in enumerate(th):
        s += f'def link{name}_{i} : LinkD := {K}\ntheorem link{name}_{i}_ok : ∃ E cs, link{name}_{i}.ok {l} {m} {Qn} E cs = true := ⟨{E}, [\n' + ',\n'.join('  ' + cd(c) for c in cs) + '], by decide +kernel⟩\n\n'
    n = len(th); hs = ' | '.join(['rfl'] * n)
    s += f'''theorem conn{name} : Conn {l} {m} tags{l}{m} [{r}] {Qn} := by
  refine ⟨[{', '.join(f'link{name}_{i}' for i in range(n))}], fun K hK => ?_, {lean(line)}, [{', '.join(S1)}],
    [{', '.join(S2)}], by decide +kernel⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with {hs}
''' + ('  exacts [' + ', '.join(f'link{name}_{i}_ok' for i in range(n)) + ']' if n > 1 else f'  exact link{name}_0_ok') + '\n\nend OrderFiveSeven\n'
    open(f'{OUT}/Checked/Conn{name}.lean', 'w').write(s); print(name, len(s), flush=True)
