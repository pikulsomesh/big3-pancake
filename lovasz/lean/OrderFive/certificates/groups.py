#!/usr/bin/env python3
"""The finite groups of lovasz/order5/ORDER5.md, section 11, that need more than the general method.
Usage: python3 groups.py BIN OUT, where BIN has the programs `table` and `gen`, and OUT is the folder OrderFive."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
BIN, OUT = sys.argv[1:3]; H = os.path.dirname(os.path.abspath(__file__))
C = open(H + '/../../../order5/out/cycles.txt').read().split('\n')
names = {}
def rels(k): return C[4 * (k - 1) + 1].replace(';', ' ').split()
def sh(cmd, inp=None): return subprocess.run(cmd, input=inp, capture_output=True, text=True, check=True).stdout
lst = lambda w: '[' + ', '.join(str('abc'.index(x)) for x in w) + ']'
big = lambda *a, inp: sh(['python3', H + '/big.py', *a], inp)
write = lambda f, s: open(f'{OUT}/{f}.lean', 'w').write(s)
# group: the groups that its quotients lead to, smaller ones
LEAD = {1: [], 2: [], 3: [], 4: [], 5: [1, 6], 6: [], 9: [10], 10: [], 14: [15], 15: [], 16: [17], 17: [], 18: [], 19: [18], 20: []}
def group(k):
    R = rels(k); tab = sh([BIN + '/table', 'e', *R]); cyc = f'{BIN}/cycle_{k}'; open(cyc, 'w').write(C[4 * (k - 1) + 3])
    write(f'Data/T{k}', big('group', str(k), cyc, inp=tab))
    reps = big('reps', cyc, inp=tab).split()
    certs = sh([BIN + '/gen', '60000', 'e'], ''.join(' , '.join(R + [w]) + '\n' for w in reps)).split('\n')[:-1]
    surv = [w for w, c in zip(reps, certs) if c == 'FAIL']; even = [w for w in surv if len(w) % 2 == 0]
    certs = ['⟨0,0,0,0,0,0,0⟩' if c == 'FAIL' else c for c in certs]
    der, steps = [], []
    for i, w in enumerate(even):
        for j in LEAD[k]:                 # the relations of the smaller group follow
            cs = [sh([BIN + '/gen', '60000', 'e'], ' , '.join(R + [w]) + ' > ' + r + '\n').strip() for r in rels(j)]
            if 'FAIL' not in cs: break
        else: raise SystemExit(f'{k} {w}')
        for n, (r, c) in enumerate(zip(rels(j), cs)):
            der.append(f'theorem d{k}_{i}_{n} : check (base 5 5 ++ (R{k} ++ [{lst(w)}])) {lst(r)} {c} = true := by decide +kernel')
        ws = ' | '.join(['rfl'] * len(rels(j)))
        steps.append(f'''  · refine cycle_{j} O X hgen fun v hv => ?_
    have hR' : ∀ v ∈ R{k} ++ [{lst(w)}], ev a b c v = 1 := fun v hv => (List.mem_append.1 hv).elim (hR v) fun h => by
      rw [List.mem_singleton.1 h]; exact h1
    simp only [R{j}, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with {ws}
''' + '\n'.join(f'    · exact derive O hR\' d{k}_{i}_{n}' for n in range(len(rels(j)))))
    imp = ''.join(f'import OrderFive.Checked.G{j}\n' for j in LEAD[k])
    end = ''
    if even:
        end = f'''  · simp only [surv{k}, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with {' | '.join(['rfl'] * len(surv))}
''' + '\n'.join('  ' + s.replace('\n', '\n  ') if len(w) % 2 == 0 else '    · exact absurd he (by decide)'
                for w, s in zip(surv, [steps[even.index(w)] if w in even else '' for w in surv]))
    elif surv: end = '  · exact absurd he (of_decide_eq_true ((List.all_eq_true.1 (show surv%d.all (fun w => decide (¬ w.length %% 2 = 0)) = true by decide)) w hw))' % k
    else: end = '  · exact absurd hw (by simp [surv%d])' % k
    nl = '\n'
    write(f'Checked/G{k}', f'''import OrderFive.Finite
import OrderFive.Data.T{k}
{imp}
/-! The group number {k} of `lovasz/order5/ORDER5.md`, section 11: all quotients that satisfy the conditions
have a Hamilton cycle. Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

noncomputable section

namespace OrderFive

open OrderSix Facts

def R{k} : List (List ℕ) := [{', '.join(map(lst, R))}]
def surv{k} : List (List ℕ) := [{', '.join(map(lst, surv))}]

theorem defs{k} : all T{k}.defOk T{k}.nd 0 = true := by decide +kernel
theorem steps{k} : all (T{k}.stepsOk (base 5 5 ++ R{k}) []) ((T{k}.nf - T{k}.nd + 31) / 32) 0 = true := by decide +kernel
theorem rows{k} : all T{k}.rowsOk ((3 * T{k}.N + 31) / 32) 0 = true := by decide +kernel
theorem inv{k} : all T{k}.invOk T{k}.N 0 = true := by decide +kernel
theorem conj{k} : all (T{k}.conjOk T{k}_reps) T{k}.N 0 = true := by decide +kernel
theorem ham{k} : all T{k}.hamOk T{k}.N 0 = true := by decide +kernel
theorem pos{k} : all T{k}.posOk T{k}.N 0 = true := by decide +kernel
theorem run{k} : runR R{k} surv{k} T{k}_reps [
{(',' + nl).join(certs)}] = true := by decide +kernel
{nl.join(der)}
theorem good{k} : Good T{k} R{k} T{k}_reps surv{k} :=
  ⟨⟨⟨all_of defs{k}, all_of steps{k}⟩, by decide +kernel, all_of rows{k}, all_of inv{k}⟩, all_of conj{k}, all_of ham{k},
    all_of pos{k}, by decide +kernel, by decide +kernel, by decide +kernel, _, run{k}⟩

theorem cycle_{k} {{G : Type*}} [Group G] [Fintype G] [DecidableEq G] {{a b c : G}} (O : Ok a b c 5 5) {{χ : G →* ℤˣ}}
    (X : Odd3 χ a b c) (hgen : Subgroup.closure {{a, b, c}} = ⊤) (hR : ∀ w ∈ R{k}, ev a b c w = 1) : HC a b c := by
  rcases good{k}.cycle O X hgen hR with h | ⟨w, hw, he, h1⟩
  · exact h
{end}

end OrderFive
''')
    return k, len(tab), surv
def points(k):
    R = rels(k); tab, R = min(((sh([BIN + '/table', 'd', *r]), r) for r in (R, R[::-1])), key=lambda x: len(x[0]))
    write(f'Data/T{k}', big('points', str(k), inp=tab))
    write(f'Checked/G{k}', f'''import OrderFive.Finite
import OrderFive.Data.T{k}

/-! The group number {k} of `lovasz/order5/ORDER5.md`, section 11: every quotient has an odd number of points.
Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

noncomputable section

namespace OrderFive

open OrderSix Facts

def R{k} : List (List ℕ) := [{', '.join(map(lst, R))}]

theorem defs{k} : all T{k}.defOk T{k}.nd 0 = true := by decide +kernel
theorem steps{k} : all (T{k}.stepsOk (base 5 5 ++ R{k}) [[1], [2]]) ((T{k}.nf - T{k}.nd + 31) / 32) 0 = true := by decide +kernel
theorem rows{k} : all T{k}.rowsOk ((3 * T{k}.N + 31) / 32) 0 = true := by decide +kernel
theorem inv{k} : all T{k}.invOk T{k}.N 0 = true := by decide +kernel
theorem down{k} : all T{k}.downOk T{k}.N 0 = true := by decide +kernel

theorem cycle_{k} {{G : Type*}} [Group G] [Fintype G] [DecidableEq G] {{a b c : G}} (O : Ok a b c 5 5)
    (hgen : Subgroup.closure {{a, b, c}} = ⊤) (hR : ∀ w ∈ R{k}, ev a b c w = 1) : HC a b c :=
  cycle_of_points ⟨⟨all_of defs{k}, all_of steps{k}⟩, by decide +kernel, all_of rows{k}, all_of inv{k}⟩
    (by decide +kernel) (all_of down{k}) (by decide +kernel) O hgen hR

end OrderFive
''')
    return k, len(tab)
with ThreadPoolExecutor(4) as ex:
    for x in list(ex.map(group, LEAD)) + list(ex.map(points, [7, 11, 24])): print(*x)
