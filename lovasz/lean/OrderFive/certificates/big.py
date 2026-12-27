#!/usr/bin/env python3
"""Writes data for OrderFive/Big.lean.
python3 big.py group NAME cycle < output of table.cpp   a group with a Hamilton cycle (a word in a, b, c)
python3 big.py points NAME < output of table.cpp        a table of points
python3 big.py words NAME < output of gen.cpp           certificates for words, one for each line
python3 big.py reps cycle < output of table.cpp         representatives of the classes, one on each line"""
import sys
sys.setrecursionlimit(100000)
def enc(w):
    n = 1
    for g in reversed(w): n = 3 * n + g
    return n
bits = lambda S, n: [S >> (n * i) & ((1 << n) - 1) for i in range((S.bit_length() + n - 1) // n + 8)]
def pack(l, n): return sum(x << (n * i) for i, x in enumerate(l))
def tree(l):                          # the lowest bit of the index comes first
    if len(l) == 1: return f'.leaf {l[0]:#x}'
    return f'.node ({tree(l[::2])}) ({tree(l[1::2]) if len(l) > 1 else ".leaf 0"})'
def full(l):
    n = 1
    while n < len(l): n *= 2
    return l + [0] * (n - len(l))
def fields(l, n): return tree(full([pack(l[i:i + 32], n) for i in range(0, len(l), 32)]))

def records(S, b, ns):                # the reasons for the facts, 32 in a leaf, and what is left of S
    s = [S >> (b * i) & ((1 << b) - 1) for i in range(S.bit_length() // b + 4)]; k = 0; recs = []
    for i in range(ns):
        n = 4 + s[k + 2] + s[k + 3]; recs.append(s[k:k + n]); k += n
    return recs, s[k:]
def blocks(R, b): return tree(full([pack(sum(R[i:i + 32], []), b) for i in range(0, len(R), 32)]) if R else [0])
def tfacts(T, r, nf): return fields([T >> ((2 * r + 2) * i) & ((1 << (2 * r + 2)) - 1) for i in range(nf)], 2 * r + 2)
HEAD = """import OrderFive.Big

/-! %s
Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

noncomputable section

namespace OrderFive
"""
mode = sys.argv[1]
if mode == 'words':
    name = sys.argv[2]
    print(HEAD % 'Certificates for words.')
    for i, l in enumerate(sys.stdin):
        r, b, nd, ns, T, S, code = [int(x, 0) for x in l.strip()[1:-1].split(',')]
        recs, s = records(S, b, ns)
        print(f"""def {name}{i} : Facts := ⟨{r}, {b}, {nd}, {nd + ns}, {tfacts(T, r, nd + ns)}, {blocks(recs, b)}⟩
def {name}{i}_n : ℕ := {s[0]}
def {name}{i}_S : ℕ := {pack(s[1:1 + s[0]], b):#x}
def {name}{i}_y : ℕ := {code}
""")
    print('end OrderFive'); sys.exit()
L = sys.stdin.read().split('\n')
N, q = int(L[0]), int(L[1]); r, b, nd, ns = map(int, L[2].split()); T, S, rho, _ = (int(x, 16) for x in L[3:7])
t = list(map(int, L[7].split())); nf = nd + ns
name = sys.argv[2]
def go(x, w):
    for g in w: x = t[3 * x + g]
    return x
recs, s = records(S, b, ns); k = 0; rows = []
for i in range(3 * N):
    n = 1 + s[k]; rows.append(s[k:k + n]); k += n
def data(): return f"""def T{name}_T : Tr := {tfacts(T, r, nf)}
def T{name}_S : Tr := {blocks(recs, b)}
def T{name}_P : Tr := {blocks(rows, b)}
def T{name}_rho : Tr := {fields([rho >> (r * i) & ((1 << r) - 1) for i in range(N)], r)}
def T{name}_tab : Tr := {fields(t, q)}
"""
DATA = f'⟨⟨{r}, {b}, {nd}, {nf}, T{name}_T, T{name}_S⟩, T{name}_P, {N}, {q}, T{name}_rho, T{name}_tab⟩'
if mode == 'points':
    print(HEAD % f'A table with {N} points.')
    print(data())
    print(f'/-- the table with {N} points -/\ndef T{name} : Data := {DATA}\n\nend OrderFive'); sys.exit()
word = {0: ()}; order = [0]
for x in order:
    for g in range(3):
        y = t[3 * x + g]
        if y not in word: word[y] = word[x] + (g,); order.append(y)
reps, conj = [], {0: None}
for x in order:                      # shortest words first
    if x in conj: continue
    k = len(reps); reps.append(word[x]); conj[x] = ((), k); todo = [x]
    for y in todo:                   # u⁻¹ y u = rep, so (gu)⁻¹ (g y g) (gu) = rep
        for g in range(3):
            z = go(0, (g,) + word[y] + (g,))
            if z not in conj: conj[z] = ((g,) + conj[y][0], k); todo.append(z)
if mode == 'reps':
    for w in reps: print(''.join('abc'[g] for g in w))
    sys.exit()
H = ['abc'.index(x) for x in open(sys.argv[3]).read().strip()]
cw = [enc(word[x]) for x in range(N)]; cu = [enc(conj[x][0]) if x else 0 for x in range(N)]
ck = [conj[x][1] if x else 0 for x in range(N)]
wq = max(x.bit_length() for x in cw + cu)
assert len(H) == N and go(0, H) == 0
el, pos, x = [], [0] * N, 0
for i, g in enumerate(H): el.append(x); pos[x] = i; x = t[3 * x + g]
assert len(set(el)) == N and max(map(len, word.values())) <= 40
print(HEAD % f'The group with {N} elements: its table with the reasons, words for conjugation, and a Hamilton cycle.')
print(data() + f"""def T{name}_cw : Tr := {fields(cw, wq)}
def T{name}_cu : Tr := {fields(cu, wq)}
def T{name}_ck : Tr := {fields(ck, wq)}
def T{name}_el : Tr := {fields(el, q)}
def T{name}_lt : Tr := {fields(H, 2)}
def T{name}_pos : Tr := {fields(pos, q)}

/-- the group with {N} elements -/
def T{name} : Cyc := ⟨{DATA},
  {wq}, T{name}_cw, T{name}_cu, T{name}_ck, T{name}_el, T{name}_lt, T{name}_pos⟩

/-- representatives of the classes of conjugate elements other than 1 -/
def T{name}_reps : List (List ℕ) := [{', '.join('[' + ', '.join(map(str, w)) + ']' for w in reps)}]

end OrderFive""")
