#!/usr/bin/env python3
"""Checked/FamilyOne.lean: five reasons imply that the square of abac commutes with ab.  Usage: python3 family_one.py BIN OUT"""
import sys
from certs import *
BIN, OUT = sys.argv[1:3]; GEN[0] = BIN + '/gen'
T = 'abac'; comm = lambda p, q: p + q + p[::-1] + q[::-1]
rel = lambda w: ['c' + w + 'c' + w, 'aba' + w + 'aba' + w, comm(w, T)]
P = {8995: W((2, 3, 2, 3)), 13364: W((3, 4, 3, 4)), 13878: W((3, 6, 3, 6))}
J = [('.word 1', rel('abcbabcb')), ('.word 8', rel('bcbcbcbcbcabca'))] + [(f'.two ({x}, {y})', [P[x], P[y]]) for x, y in ((8995, 13364), (8995, 13878), (13364, 13878))]
s = '''import OrderFiveSeven.Reasons
import ShortRel.Final

/-! The first family: five of the reasons imply that the square of `abac` commutes with `ab`. Then Theorem 2 of
`SHORT_RELATIONS.md` gives a Hamilton cycle. Written by `certificates/family_one.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

open OrderSix PathTheorem HardCase
open OrderFive (HC commW ev_rev)

def famOne : List Reason := [%s]
/-- the square of `abac` commutes with `ab` -/
def oneW : List ℕ := commW (OrderFive.tw ++ OrderFive.tw) [0, 1]

''' % ', '.join(j[0] for j in J)
for i, (r, R) in enumerate(J):
    A, n, S, _ = parts(gen(7, 7, R, comm(T + T, 'ab'), 'e', 120000))
    s += f'theorem famOne_{i} : ∃ C : ED, C.ok 7 7 (Reason.rels ({r})) oneW = true := ⟨⟨{A}, {n}, {S}⟩, by decide +kernel⟩\n\n'
s += '''universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}

theorem famOne_ok (O : OkS a b c 7 7) (L : Loop a b c χ) {R : Reason} (hR : R ∈ famOne) (h : R.Holds a b c) : HC a b c := by
  have key : ∃ C : ED, C.ok 7 7 R.rels oneW = true := by
    simp only [famOne, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl
    exacts [%s]
  obtain ⟨C, hC⟩ := key
  have h1 := big_elem O.toOk hC h
  refine _root_.ShortRel.inverting_aux L ?_
  simp only [oneW, commW, ev_append, ev_rev O.I, ev_tw] at h1
  have e : ev a b c [0, 1] = a * b := by simp [ev_cons]
  simp only [ev_append, ← pow_two, e] at h1
  change turn a b c ^ 2 * (a * b) = a * b * turn a b c ^ 2
  rw [← mul_assoc, ← mul_assoc] at h1
  exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h1)

end OrderFiveSeven
''' % ', '.join(f'famOne_{i}' for i in range(len(J)))
open(f'{OUT}/Checked/FamilyOne.lean', 'w').write(s)
