# Burnt pancakes: an upper bound below 2n

**Claim.** For every eps > 0 there is C such that every stack of n burnt pancakes can be sorted, all burnt sides
down, with at most (148/81 + eps) n + C signed prefix flips. So delta = 14/81 = 0.1728..., 148/81 = 1.8271...

Better constants: 27/16 in [`BURNT-27-16.md`](BURNT-27-16.md), 5/3 in [`BURNT-5-3.md`](BURNT-5-3.md), and 3/2, which is best possible, in a
preprint of Y. Li that is cited there.

Status: see the end of this file (what is proved in Lean, what is only computed). We make no claim of novelty.
It uses the joining lemma of Qin, Sun and Wang (arXiv 2612.29200), which this project has proved in Lean (`joining`).

## 0. Notation
Ends are (a, b); x' is the other end of the same pancake. links(T) is the set of pairs of touching ends of a stack T.
P is the given stack, Q the target. G, H are subsets of links(P), links(Q). For an end e write p(e), q(e) for the end
linked to it in G, in H. A plan starts from G, keeps F, cuts all other links once, and makes exactly the contacts E.
The signed joining lemma (`JoiningS`): if the P-plan keeps F and makes E, the Q-plan keeps E and makes F, E and F are
disjoint, at most L links of P and of Q are missing, and both plans are `Flexible` with constants that do not depend on
n, then Q is reached from P in at most 2n - |E| - |F| + c(L+1) + eps n signed flips (n large).
It is `batching_joiningS` in `Joining.lean`; the unsigned `Joining` follows from it.

## 1. No common link: the operation
Let x be an end with H-link {x, t}, t = q(x). Call x a *role* if the links
  p1 = {x, p(x)},  p2 = {x', p(x')},  p3 = {t, p(t)}
exist in G and are different. Write tri(x) = {p1, p2, p3}. The operation op(x) has two rows of (in, out) visits:
  row 1: (p(x'), x');    row 2: (p(t), t), (x, p(x)).
Row 2 makes the contact {t, x}. Three cuts, one wanted link.

**Why it works at any time.** Take roles X with pairwise disjoint tri. After row 1, the pancake b of x is linked at most
at x: the link at x' is cut, and a contact at x' would belong to a role y with x' = y or x' = q(y), whose tri contains
p2. So when the cuts of row 2 are open, b alone is a piece. In row 2 the ends are p(t), t, x, p(x), and b lies on no
piece with the other three. By the matching property at most one of p(t)~p(x), t~p(x) holds.
If t and p(x) are on one piece, use the order [cut 2 reversed, cut 1]; otherwise
use the order [cut 1, cut 2]. In both the run is right and the linked slots face each other (`works_ordRow` pattern).
The direction is fixed, so nothing can be blocked. One-cut rows always work.

## 2. One role always exists
Let P and Q have no common link, and let {e, f} be in H with all of e, e', f, f' linked in G. Then e or f is a role.
p(e) = f is excluded (common link) and p(e) = e' is impossible. So e fails only if {e', f} is in G, and f fails only if
{f', e} is in G. Both together would be two links of the stack P between the same two pancakes, impossible.
An end e for which neither e nor q(e) is a role ("bad") has e unlinked in H, or one of e, e', q(e), q(e)' unlinked in
G. At most 2L+2 ends are unlinked in G, the same in H. So there are at most 5(2L+2) = 10(L+1) bad ends.

## 3. Packing
**First side.** Let X be a maximal set of roles with pairwise disjoint tri. For x in X put
N(x) = {x, x', p(x), p(x)', p(x'), p(x')', t, t', p(t), p(t)'}. If tri(r) meets tri(x), then r or q(r) is in N(x).
N(x) and q(N(x)) together have at most 18 elements, since q swaps x and t. Every end that is not bad lies in such a
set, so 18|X| >= 2n - 10(L+1). Put E = { {x, q(x)} : x in X }; |E| = |X|.

**Second side.** Exchange P and Q. A role y for this side has the P-link {y, p(y)} to be made and three Q-links to be
cut. We also need: its three Q-links are not in E, and {y, p(y)} is not in any tri(x). The ends lost by this lie in
{x, x', t, t', p(x), p(x'), p(t), p(t')} for some x in X, so at most 8|X| ends. A maximal Y has
18|Y| >= 2n - 10(L+1) - 8|X|. Put F = { {y, p(y)} : y in Y }.

Sum: |E| + |F| >= |X| + (2n - 10(L+1) - 8|X|)/18 = n/9 + (5/9)|X| - (5/9)(L+1) >= (14/81) n - (L+1).

E and F are disjoint because P and Q have no common link. F is not cut in the P-plan, E is not cut in the Q-plan.

## 4. The plans
P-plan: from G, keep F, operations op(x) for x in X, and one-cut operations for all other links of G \ F.
Q-plan: the same with the letters exchanged. Each operation has at most 3 cuts. Contacts are not links of G, and all
cuts are different links of G, so any order of whole operations is a legal order, and by section 1 every row works.

## 5. The conflict graph
Cut P into blocks of K consecutive pancakes and let G be the links inside blocks (same for Q). At most n/K + 1 links are
missing. Give a pancake a the number of its block, except that a pancake b of a role x whose operation is finished
gets the block of q(x). In every state between whole operations this number is constant along all present links:
 - a present G-link touches no finished b (both links of b are cut), and its two ends are in one block;
 - a contact {q(x), x} joins b, which has the block of q(x), to the pancake of q(x), which is itself not a finished b
   (its link at q(x) is in tri(x), and the tri are disjoint).
A cut not yet done does not touch a finished b. So two unfinished operations with cuts on one piece have cuts in one
block. An operation has at most 3 cuts, a block at most 2K ends: the degree is at most 6K, independent of n.

## 6. Common links
If P and Q share a link {x', y}, glue the two pancakes to one. A flip of the glued stack is one flip of the real stack
(cut above or below the pair), and both glued stacks are signed stacks of n-1 pancakes. So the distance for (P, Q) is
at most the largest distance for n-1 pancakes, and induction on n gives the claim, since the bound grows with n.

## 7. Conclusion
Choose K > const/eps; then L <= n/K + 1 costs at most (eps/2) n + const. For n below the threshold of `JoiningS` use
3n + 3 flips (`near_sort`).

## Remarks
 - The one-sided version (F empty) gives delta = 1/9, i.e. 17/9.
 - 14/81 is what the crude greedy count gives. No attempt was made to optimise it.

## What was checked by computer
A simulation script (`sim_burnt.py`, not in this repository) carries out both plans in random orders of the operations with real signed flips (random signs, all signs
equal, Q = -I, reversed, swapped pairs; n = 12, 25, 40; blocks of 5, 9 and one block). It checks every row, the final
links, the number of cuts, the packing counts, and that pieces join uncut cuts of one block only. No failure. It saved
about 13 to 17 links at n = 40, more than the proved count. It does not test the joining lemma itself.

## Status
**Proved in Lean** (Lean 4.35.0, no `sorry`; axioms propext, Classical.choice, Quot.sound; `leanchecker` passes on
Joining, JoiningProof, BurntPlan, BurntCount, Burnt): sections 1 to 7 (not the 17/9 remark and the computer check).

    theorem Pancake.FT.burnt_upper (ε : ℚ) (hε : 0 < ε) :
        ∃ C : ℚ, ∀ n : ℕ, (burnt n : ℚ) ≤ (148 / 81 + ε) * n + C

 - `burnt n` = sInf {m | every Full signed stack T on Fin n has some k ≤ m with SReach k T (sorted n)}; `burnt_spec` shows
   that burnt n flips are enough for every stack. A Python search written from the same definition gives
   burnt 1..5 = 1, 4, 6, 8, 10.
 - `batching_joiningS` (Joining.lean): the joining lemma with signs. `joining` is now derived from it.
 - `burnt_plan` (BurntPlan.lean): sections 1, 4, 5. `role_or_role`, `pack_main` (BurntCount.lean): sections 2, 3.
 - `two_plans`, `glue`, `reach_upper`, `burnt_upper` (Burnt.lean): sections 3, 5, 6, 7.

**Only computed:** the runs of `sim_burnt.py`. **Not done here:** an explicit C, a full literature check. A better constant is in [`BURNT-27-16.md`](BURNT-27-16.md).
