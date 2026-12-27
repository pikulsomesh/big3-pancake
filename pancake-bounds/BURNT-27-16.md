# Burnt pancakes: the constant 27/16

**Claim.** For every eps > 0 there is C such that burnt(n) <= (27/16 + eps) n + C for every n. Here 27/16 = 1.6875.
This improves the constant 148/81 of [`BURNT.md`](BURNT.md), whose sections 0, 6 and 7 are used without a change.

**Proved in Lean** (`burnt_upper_27_16` in `BurntBetter.lean`; no `sorry`; axioms propext, Classical.choice, Quot.sound).

P and Q are stacks without a common link. G, H are their links inside blocks of K pancakes, with partner maps p and q.
x' is the other end of the pancake of x. All counts are up to O(n/K + 1).

## 1. Choosing a quarter of the links (`BurntPick.lean`)
Go through the links of Q from top to bottom and choose a link {x, q(x)} if it has no conflict with one chosen before.
Two links conflict if p leads from an end of one to an end of the other, or if they follow each other in Q. A link has
at most four conflicts, and one of them (the link just above) comes earlier, so a chosen link rules out at most four
links with itself. So at least n/4 links are chosen. The same holds if some ends are forbidden: each costs one link.

 - **E**: choose links of Q, both ends linked in G. Then |E| >= n/4.
 - Of the two ends of a chosen link call x the one with less room: the number of pancakes of its P-block beyond x'.
 - **F**: choose links of P in the same way with p and q exchanged, where x, q(x) and x' are forbidden for every
   chosen x of E. Then |F| >= (n - 3|E|)/4.

Sum: |E| + |F| >= n/4 + |E|/4 >= 5n/16, and the cost is 2n - |E| - |F| + o(n).

## 2. The plan (`BurntGuard.lean`)
The P-plan keeps F and makes E. For a chosen x it has the single row (p(t), t), (x, p(x)) with t = q(x): two cuts and
the contact {t, x}. All other links of G \ F are cut one by one.

**Guards.** Let far(x) = x' if x' is not at a kept link; if {x', u} is kept, let far(x) = u'. The pancake of x and the
one of u form a kept block with the ends x and far(x). If the link at far(x) is cut before the row of x, or never was
there, then during the row this block is a piece of its own (no contact is made at far(x), see below), and the row works
as in BURNT.md, section 1. The operation that cuts the link at far(x) is the parent of x.

**Trees.** The parent is a single link, or the row of a chosen y with q-partner s, where p(far(x)) is y or s. The room of
p(far(x)) is less than the room of x, and y has at most the room of s. So the room goes down from x to its parent, and
the depth is at most K + 2. An item has at most four children. So a tree has at most 5^(K+2) items. A tree, sorted by
room, is one operation, and the trees can be done in any order.

**Conflicts.** Give the pancakes of the kept block of a finished x the P-block number of q(x), and all others their own. The
number is constant on every piece, so operations that meet have cuts in a common P-block. The degree is bounded.

**What must hold, and why.**
 - In the P-plan far(x) = x', since x' is forbidden for F. No contact is made at x', since chosen links of E do not
   follow each other. The cuts at x and q(x) are not in F, since these ends are forbidden.
 - In the Q-plan (keep E, make F) let y be chosen. If y' is at no link of E, then far(y) = y' as before. Otherwise y' is x or
   q(x) for a chosen x of E. It is not x, since then y = x', which is forbidden. So y' = q(x) and far(y) = x'. No contact
   is made there, since x' is forbidden, and x' is at no link of E, since links of E do not follow each other.
 - Different rows have different cuts, since p does not lead from one chosen link of E to another.

## Remarks
 - With F empty this gives 7/4.
 - Not done: a better constant, an explicit C, a literature check for this constant.
