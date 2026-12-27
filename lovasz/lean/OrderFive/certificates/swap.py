#!/usr/bin/env python3
"""Exchange of a and b, and the order of abac. Usage: python3 swap.py BIN OUT, as groups.py. Writes OUT/Checked/Swap.lean."""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor
BIN, OUT = sys.argv[1:3]
W4 = 'bcbacabcbc'
inv2 = lambda w: ['c' + w + 'c' + w, 'aba' + w + 'aba' + w]
ew = lambda x: 'ac' * (x // 2) + 'a' * (x % 2)
def gen(R):
    r = subprocess.run([BIN + '/gen', '20000', 'e'], input=' , '.join(R) + '\n', capture_output=True, text=True, check=True).stdout.strip()
    assert r != 'FAIL'
    return r
with ThreadPoolExecutor(4) as ex:                 # the order is that of listO 5
    O = list(ex.map(gen, [inv2(W4) + ['b' + ew(i) + 'b' + ew(j)] for i in range(1, 10) for j in range(1, 10) if (i + j) % 2 == 0]))
    T = list(ex.map(gen, [['abac'], ['abacabac']]))
open(OUT + '/Checked/Swap.lean', 'w').write('''import OrderFive.Far

/-! Relations for the exchange of `a` and `b` if the word number 15 is a power of `abac`, and the order of `abac`.
Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

namespace OrderFive

open OrderSix

theorem swap_ok : ∃ cs, runW (invRel (places.getD 15 [])) (listO 5) cs = true := ⟨[
''' + ',\n'.join(O) + '''], by decide +kernel⟩

theorem order_ok : ∃ cs, runW [] [tw, tw ++ tw] cs = true := ⟨[
''' + ',\n'.join(T) + '''], by decide +kernel⟩

end OrderFive
''')
