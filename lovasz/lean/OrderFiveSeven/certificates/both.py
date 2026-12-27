#!/usr/bin/env python3
"""Pairs of words that cannot both be powers of abac, the words of Both.lean, and |abac| > 2.
Usage: python3 both.py BIN OUT, where BIN has the program `gen`, and OUT is the folder OrderFiveSeven."""
import sys
BIN, OUT = sys.argv[1:3]
from certs import *
from words import *
GEN[0] = BIN + '/gen'
def find(l, m, rs):                   # small tables first
    for lim in (3000, 30000, 130000):
        try: return cd(gen(l, m, rs, None, 'd', lim))
        except AssertionError: pass
    raise SystemExit(f'not found {l} {m} {rs}')
ew = lambda i: 'ac' * (i // 2) + 'a' * (i % 2)
def listU(l): return ['b' + ew(i) + 'b' + ew(j) for i in range(1, 2 * l) for j in range(i, 2 * l) if (i + j) % 2 == 0]
def out(name, doc, ths, imp='Both'):
    s = f'''import OrderFiveSeven.{imp}

/-! {doc} Written by `certificates/both.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

'''
    for n, st, l, m, R in ths:
        cs = many(lambda r: find(l, m, r), R)
        s += f'theorem {n} : ∃ cs, {st} cs = true := ⟨[\n' + ',\n'.join('  ' + c for c in cs) + '], by decide +kernel⟩\n\n'
    open(f'{OUT}/Checked/{name}.lean', 'w').write(s + 'end OrderFiveSeven\n')
T = 'abac'
out('Pairs', 'Two good words are not both powers of `abac`, and `|abac| > 2`.', [
    ('ord57_ok', 'runL 5 7 [] ordW', 5, 7, [[T], [T + T]]), ('ord75_ok', 'runL 7 5 [] ordW', 7, 5, [[T], [T + T]]),
    ('pairs57_ok', 'runL 5 7 [] (pairsL words57 goodP57)', 5, 7, [inv(W57[i]) + inv(W57[j]) for i, j in PAIRS57]),
    ('pairs75_ok', 'runL 7 5 [] (pairsL words75 goodP75)', 7, 5, [inv(W75[i]) + inv(W75[j]) for i, j in PAIRS75])], 'OneSide\nimport OrderFiveSeven.Both')
out('Swap', '`a` and `b` can be exchanged if a bad word holds.',
    [(f'swap57_{i}', f'runL 5 7 ((wordsOf words57 [{i}]).flatMap OrderFive.invRel) ((listU 5).map fun w => [w])', 5, 7, [inv(W57[i]) + [w] for w in listU(5)])
     for i in range(7)] +
    [(f'swap75_{k}', f'runL 7 5 ((wordsOf words75 {js}).flatMap OrderFive.invRel) ((listU 7).map fun w => [w])', 7, 5,
      [[r for j in js for r in inv(W75[j])] + [w] for w in listU(7)]) for k, js in enumerate(BAD75)])
for i in range(7):
    ks = [k for k in range(9) if (i, k) not in LEFT]
    out(f'Cross{i}', 'Two bad words, one for `a, b, c` and one for `b, a, c`.',
        [(f'cross_{i}', f'runL 5 7 [] ({ks}.map fun k => crossR [{i}] (bad75.getD k []))', 5, 7, [cross([i], BAD75[k]) for k in ks])])
out('Alone', 'Bad words that hold alone.',
    [(f'alone_{i}_{k}', f'runL 5 7 [] ((others {i}).map fun j => crossR [{i}, j] [{k}])', 5, 7, [cross([i, j], [k]) for j in range(12) if j != i])
     for i, k in ((0, 2), (0, 7), (1, 5))])
