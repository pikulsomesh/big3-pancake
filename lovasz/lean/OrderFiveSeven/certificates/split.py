#!/usr/bin/env python3
"""splits Checked/X.lean into Checked/X_p0.lean, ... and X.lean, each at most about LIMIT bytes; the links of large theorems get
theorems of their own (ConnParts.lean).  Usage: python3 split.py LIMIT FILE"""
import os, sys, re
L, f = int(sys.argv[1]), sys.argv[2]; s = open(f).read(); i = s.index("\ntheorem ") + 1; head, body = s[:i], s[i:s.rindex("end OrderFiveSeven")]
head = head.replace('import OrderFiveSeven.Tree\n', 'import OrderFiveSeven.ConnParts\n')
T = []
for t in re.split(r'(?m)^(?=theorem )', body)[1:]:
    m = re.match(r'theorem (\w+) : Good\.\{u\} (\d+) (\[.*\]) (\d+) :=\n  Good\.conn (\[.*?\]) (\[.*?\]) \[\n', t)
    if len(t) < 600000 or not m: T.append(t); continue
    n, k, args, i_, Hs, J = m.groups(); rest = t[m.end():]
    lines = rest.split('\n'); D = []; cur = []
    for a, l in enumerate(lines):
        cur.append(l)
        if re.match(r'  \((true|false), \d+\) \[', l): tail = '\n'.join(lines[a:]); cur.pop(); break
        if l.startswith('  (⟨') and len(cur) > 1: D.append(cur[:-1]); cur = [l]
    D.append(cur); D = ['\n'.join(d).rstrip().rstrip(',') for d in D]; assert D[-1].endswith(']'), D[-1][-50:]; D[-1] = D[-1][:-1]
    # the arguments S V N
    a, d, parts = 0, 0, []
    for p, c in enumerate(args):
        d += (c == '[') - (c == ']')
        if d == 0 and c == ']': parts.append(args[a:p + 1].strip()); a = p + 1
    S, V, N = parts
    for j, x in enumerate(D):
        T.append(f'noncomputable def {n}_L{j} : LinkD × ED × List CD :=\n{x}\ntheorem {n}_l{j} : linksOk 7 7 (caseW {S} {V}) (caseR {S} {V} {i_}) {N} [{n}_L{j}] = true := by decide +kernel\n\n')
    al = ''.join(f'List.forall_mem_cons.2 ⟨{n}_l{j}, ' for j in range(len(D))) + 'List.forall_mem_nil _' + '⟩' * len(D)
    u = tail.replace('(by decide +kernel)', f'(by decide +kernel)\n  ({al})', 1)
    T.append(f'theorem {n} : Good.{{u}} {k} {args} {i_} :=\n  Good.connP {Hs} {J} [{", ".join(f"{n}_L{j}" for j in range(len(D)))}]\n{u}')
P = [[]]
for t in T:
    if P[-1] and sum(map(len, P[-1])) + len(t) > L: P.append([])
    P[-1].append(t)
n = f[:-5]; mod = 'OrderFiveSeven.Checked.' + os.path.basename(n); imp = re.search(r'(?m)^import .*$', head)[0]
for k, p in enumerate(P):
    h = head if k == 0 else head.replace(imp, f'import {mod}_p{k - 1}', 1)
    last = k == len(P) - 1
    open(n + ('' if last else f'_p{k}') + '.lean', 'w').write(h + ''.join(p) + 'end OrderFiveSeven\n')
print(len(P))
