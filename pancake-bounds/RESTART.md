# Restart: two statements that would give a constant below 4/3

**No bound below 4n/3 is proved here.** Proved in Lean: if `MixedFree (4/3) (4/3 + w)` and `SiteGain w` hold for one w with 0 <= w < 4/3, then there are
delta > 0 and C with P(n) <= (4/3 - delta) n + C for every n (`restart`). Both statements are open in Lean. They are definitions, not axioms.

Files: `RestartGlue`, `RestartRandom`, `RestartSched`, `Restart`. No `sorry`; axioms propext, Classical.choice, Quot.sound; `leanchecker` accepts all four.

## The two statements
**`Mixed A W`.** Some pancakes (the set S) have a fixed sign in Q, the others do not. For every eps > 0 there is C such that P can be turned into Q with at most
(A + eps) flips for every unsigned pancake, (W + eps) for every signed one, and C more. `MixedFree` asks this only for stacks without a common link; for A <= W <= 2A it is the same (`mixed_of_free`).

**`SiteGain w`.** There are B, eta > 0 and D such that all stacks P and Q of n pancakes have *sites* with these properties.
 - A site is a list of rows with at most B cuts in all. No link of P is cut twice.
 - Every contact joins two neighbours of Q. The signs of Q are free.
 - The sites work in every order.
 - eta n <= (1/3 + w)|E| - w t - 2 r + D (c + 1). Here E are the contacts, t is the number of pancakes with a contact, r the number of rows, c the number of common links of P and Q.

A block of k pancakes made by the sites counts (k - 1)/3 - w. For w = 1/3 (a signed pancake costs 5/3) that is (k - 2)/3, for w = 2/3 (it costs 2) it is (k - 3)/3.

## The proof
1. **Few extra flips** (`go_near`). The sites lead from P to a stack T. T keeps all links of P that no site cuts. The cost is |E| + 2r + eps n + C, up to a few sites that are given up.
   - *Schedule* (`exists_good`). Every site gets a random class out of m, and every link is cut with probability 1/K. For a fixed set of finished sites, the piece of a pancake then has mean length at most 2K (`reach_mean`).
     A site is given up if it is in one of the last classes, if one of its links is cut, or if it shares a piece with another site of its class. This happens rarely if m is large after K (`exists_colour`).
     A site that is given up has all its links of P removed, not kept. So the pieces only get shorter, and the other sites still work.
   - *Glue* (`short_joining`). The links that P and T share are glued one after the other, together with the plan. Then `joining_phases` applies to the rest. Without this step the cost would be about n.
     Some common links are given up so that the contacts of T lie in short blocks (`run_blocks`).
2. **Glue the contacts** (`glue_common`). n - |E| pancakes are left, and t - |E| of them are signed. The mixed bound gives (4/3)(n - |E|) + w (t - |E|).
3. **Sum:** (4/3) n - ((1/3 + w)|E| - w t - 2r) + small terms.
4. **Common links.** If c >= theta n, no sites are needed: gluing the common links saves at least (4/3 - w) c. If c < theta n, the term D c is less than half of eta n.

## What is not used
No bound on how many sites meet a common piece, no conflict graph, and no condition on the plan behind the mixed bound: that one starts again from T.
