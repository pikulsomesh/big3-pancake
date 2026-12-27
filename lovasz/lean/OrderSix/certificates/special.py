#!/usr/bin/env python3
"""The three small groups of lovasz/order6/ORDER6.md, section 6.3.
Usage: python3 special.py NAME cycle_file < output of table.cpp, or: python3 special.py words < output
The first writes the table, the words that conjugate each element to a representative of its class, and
the Hamilton cycle, for Lean. The second prints the representatives, one word on each line."""
import sys
L = sys.stdin.read().split('\n')
N, q = int(L[0]), int(L[1]); r, b, nd, ns = L[2].split(); T, S, rho, tab = L[3:7]
t = list(map(int, L[7].split())); go = lambda x, w: x if not w else go(t[3 * x + w[0]], w[1:])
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
enc = lambda w: 1 if not w else 3 * enc(w[1:]) + w[0]
if sys.argv[1] == 'words':
    for w in reps: print(''.join('abc'[g] for g in w))
else:
    sys.setrecursionlimit(10000)
    name = sys.argv[1]; H = ['abc'.index(x) for x in open(sys.argv[2]).read().split('\n')[2].strip()]
    assert len(H) == N and go(0, H) == 0 and len({go(0, H[:i]) for i in range(N)}) == N
    print(f'''import OrderSix.Table

/-! The table of the group with {N} elements, the words for conjugation, and the Hamilton cycle. Written
by `certificates/make.sh`. -/

set_option maxRecDepth 100000

namespace OrderSix

def cT_{name} : Cert := ⟨{r}, {b}, {nd}, {ns}, {T}, {S}, 0⟩

def tab_{name} : Tab := ⟨{N}, {q}, {rho}, {tab}⟩

/-- representatives of the classes of conjugate elements -/
def reps_{name} : List (List ℕ) := [{', '.join('[' + ', '.join(map(str, w)) + ']' for w in reps)}]

def conj_{name} : List (ℕ × ℕ × ℕ) := [
{', '.join(f'({enc(word[x])}, {enc(conj[x][0])}, {conj[x][1]})' for x in range(1, N))}]

def ham_{name} : ℕ := {enc(H)}

end OrderSix''')
