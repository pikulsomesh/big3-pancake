#!/usr/bin/env python3
"""splits Checked/X.lean into Checked/X_p0.lean, ... and X.lean, each at most LIMIT bytes.  Usage: python3 split.py LIMIT FILE"""
import os, sys, re
L, f = int(sys.argv[1]), sys.argv[2]; s = open(f).read(); i = s.index('\ntheorem ') + 1; head, body = s[:i], s[i:]
T = re.split(r'(?m)^(?=theorem )', body)[1:]; P = [[]]
for t in T:
    if P[-1] and sum(map(len, P[-1])) + len(t) > L: P.append([])
    P[-1].append(t)
n = f[:-5]; mod = 'OrderFiveSeven.Checked.' + os.path.basename(n); imp = re.search(r'(?m)^import .*$', head)[0]
for k, p in enumerate(P):
    h = head if k == 0 else head.replace(imp, f'import {mod}_p{k - 1}', 1)
    last = k == len(P) - 1; b = ''.join(p)
    open(n + ('' if last else f'_p{k}') + '.lean', 'w').write(h + b + ('' if last else 'end OrderFiveSeven\n'))
print(len(P))
