"""Certificates for OrderFiveSeven/Relations.lean, from the output of gen.cpp."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
W = lambda t: ''.join('a' + 'bc' * (y // 2) + 'b' * (y % 2) for y in t)   # the word a y1 a y2 ...
def pack(l, n): return sum(x << (n * i) for i, x in enumerate(l))
def tree(l):                          # the lowest bit of the index comes first
    if len(l) == 1: return f'.leaf {l[0]:#x}'
    return f'.node ({tree(l[::2])}) ({tree(l[1::2])})'
def full(l):
    n = 1
    while n < len(l): n *= 2
    return l + [0] * (n - len(l))
def fields(l, n): return tree(full([pack(l[i:i + 32], n) for i in range(0, len(l), 32)]))
def records(S, b, ns):                # the reasons for the facts, and what is left of S
    s = [S >> (b * i) & ((1 << b) - 1) for i in range(S.bit_length() // b + 4)]; k = 0; recs = []
    for i in range(ns):
        n = 4 + s[k + 2] + s[k + 3]; recs.append(s[k:k + n]); k += n
    return recs, s[k:]
def blocks(R, b): return tree(full([pack(sum(R[i:i + 32], []), b) for i in range(0, len(R), 32)]) if R else [0])
def parts(line):                      # facts, length of the path, path, code
    r, b, nd, ns, T, S, code = [int(x, 0) for x in line.strip()[1:-1].split(',')]
    recs, s = records(S, b, ns); q = 2 * r + 2
    A = f'⟨{r}, {b}, {nd}, {nd + ns}, {fields([T >> (q * i) & ((1 << q) - 1) for i in range(nd + ns)], q)}, {blocks(recs, b)}⟩'
    return A, s[0], f'{pack(s[1:1 + s[0]], b):#x}', code
def cd(line):
    A, n, S, y = parts(line); return f'⟨{A}, {n}, {S}, {y}⟩'
GEN = [None]
def gen(l, m, rels, target=None, mode='d', lim=3000, sub=()):
    s = ' , '.join(rels) + (f' > {target}' if target is not None else '') + (' >> ' + ' , '.join(sub) if sub else '')
    r = subprocess.run([GEN[0], str(lim), mode, str(l), str(m)], input=s + '\n', capture_output=True, text=True).stdout.strip()
    assert r and r != 'FAIL', (l, m, rels, target)
    return r
def many(f, L):
    with ThreadPoolExecutor(os.cpu_count()) as e: return list(e.map(f, L))
