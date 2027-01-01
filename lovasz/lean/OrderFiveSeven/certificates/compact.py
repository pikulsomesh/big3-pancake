#!/usr/bin/env python3
"""Rewrites the tables in Lean files as strings for `tab%` (OrderFiveSeven/Read.lean), which Lean reads much faster.  Usage: python3 compact.py FILE ..."""
import re, sys
def conv(t):
    """a table ⟨...⟩ as a string: constructors in front of their arguments, numbers in base 16"""
    d = 0; n = [0]; inner = False
    for x in re.finditer(r'[⟨⟩(),]', t):
        c = x[0]
        if c in '⟨(': d += 1; inner |= c == '⟨' and d == 2
        elif c in '⟩)': d -= 1
        elif d == 1: n[0] += 1
    k = {5: 'F'}[n[0]] if not inner else {2: 'E', 3: 'C', 4: 'W', 5: 'D'}[n[0]]
    o = []; first = True
    for x in re.findall(r'⟨|\.node|\.leaf|0x[0-9a-f]+|\d+', t):
        if x == '⟨': o.append(k if first else 'F'); first = False
        elif x == '.node': o.append('N')
        elif x == '.leaf': o.append('L')
        else: o.append(f'{int(x, 0):x}')
    lines, cur = [], ''
    for x in o:
        if len(cur) + len(x) > 150 and cur: lines.append(cur); cur = ''
        cur += (' ' if cur else '') + x
    return '(tab% "' + '\n'.join(lines + [cur]) + '")'
def compact(s):
    out, i = [], 0
    for m in re.finditer(r'⟨(?=⟨?\d+, \d+, \d+, \d+, \.(?:node|leaf))', s):
        if m.start() < i: continue
        d = 0
        for x in re.compile('[⟨⟩]').finditer(s, m.start()):
            d += 1 if x[0] == '⟨' else -1
            if d == 0: break
        out += [s[i:m.start()], conv(s[m.start():x.end()])]; i = x.end()
    s = ''.join(out) + s[i:]
    if 'import OrderFiveSeven.Read' not in s: s = 'import OrderFiveSeven.Read\n' + s
    return s
def items(t):
    """the entries of a list, at the outer level"""
    o, d, k = [], 0, 0
    for x in re.finditer(r'[⟨⟩(),]', t):
        if x[0] in '⟨(': d += 1
        elif x[0] in '⟩)': d -= 1
        elif d == 0: o.append(t[k:x.start()].strip()); k = x.end()
    return o + [t[k:].strip()]
def split_runs(s, n=50):
    """long lists of certificates for `runL` in parts of n certificates"""
    def f(m):
        nm, R, L, c = m[1], m[2], m[3], items(m[4])
        if len(c) <= n: return m[0]
        q = (len(c) + n - 1) // n; o = ''
        for j in range(q): o += f'theorem {nm}_{j} : ∃ cs, runL 7 7 {R} (part {n} ({L}) {j}) cs = true := ⟨[\n' + ',\n'.join(c[n * j:n * j + n]) + '], by decide +kernel⟩\n'
        return o + f'theorem {nm} : ∃ cs, runL 7 7 {R} ({L}) cs = true := runL_parts (n := {n}) (q := {q}) (by decide +kernel) fun j hj => by\n  interval_cases j\n  exacts [' + ', '.join(f'{nm}_{j}' for j in range(q)) + ']\n'
    t = re.sub(r'(?m)^theorem (\S*_rep) : ∃ cs, runL 7 7 (\S+|\(.*?\)) \((\(\(repW [^⟨]*?\[w\])\) cs = true := ⟨\[\n([^⟧]*?)\], by decide \+kernel⟩', f, s)
    return 'import OrderFiveSeven.Chunks\n' + t if t != s else s
if __name__ == '__main__':
    for f in sys.argv[1:]:
        s = open(f).read()
        if 'tab% "' not in s: open(f, 'w').write(compact(split_runs(s)))
