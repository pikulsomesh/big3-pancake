#!/usr/bin/env python3
"""Certificates for OrderFiveSeven/Impossible.lean: some relations are impossible."""
import sys
from certs import *
sw = lambda s: s.translate(str.maketrans('ab', 'ba'))
def digits(n):
    s = '%x' % n; return tuple(int(x, 16) for x in s.zfill(3 if len(s) < 4 else 4))
cyc = lambda n: W(digits(n))
extra = [1193, 1146, 15060, 8774, 11383, 10888, 9161, 13402, 9898, 26507, 9020, 48573]
extraP = []       # set by the caller, the list extraP77
def tr(*a, **k):
    try: return gen(7, 7, *a, **k)
    except AssertionError: return None
def ed(line): A, n, S, _ = parts(line); return f'⟨{A}, {n}, {S}⟩'
def co(line): A, n, S, _ = parts(line); return f'.co {A} {n} {S}'
def reason(R, L, both=True):
    got = {}
    def el(s, n):
        if (s, n) not in got: got[s, n] = tr(R, sw(cyc(n)) if s else cyc(n), 'e', L)
        return got[s, n]
    for s in (0, 1) if both else (0,):
        for n in extra:
            if el(s, n): return f'.one {str(bool(s)).lower()} {n} {ed(el(s, n))}'
        for i, j in extraP:
            if el(s, i) and el(s, j): return f'.two {str(bool(s)).lower()} {i} {j} {ed(el(s, i))} {ed(el(s, j))}'
def ct(R, Q, lims=(3000, 30000, 300000), rs=True):
    """a certificate that the relations R are impossible when the words of Q are powers of t"""
    for L in lims:
        x = tr(R, None, 'd', L)
        if x: return '.cd ' + cd(x)
        x = tr(R, 'a', 's', L, ['aba', 'c'] + Q)
        if x: return co(x)
        if rs:
            x = reason(R, L)
            if x: return x

def wd(R, w, lims=(3000, 30000, 100000, 300000, 1000000, 3000000)):
    """a table of cosets of <b,c> with paths for w and for a w a (`WD`); two tables where that is shorter or needed"""
    for L in lims:
        x = tr(R, w, 's', L, ['b', 'c'])
        if not x: continue
        y = tr(R, 'a' + w + 'a', 's', L, ['b', 'c'])
        if not y: continue
        A, n, S, _ = parts(x); A1, n1, S1, _ = parts(y)
        if A == A1: return f'⟨{A}, {n}, {S}, {n1}, {S1}⟩'
        return f'{ed(x)}, {ed(y)}'
