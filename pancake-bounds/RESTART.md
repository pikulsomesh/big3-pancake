# Restart: one statement that would give a constant below 4/3 (open)

*The bound below 4n/3 for all stacks is proved elsewhere, by another route: see [`BELOW.md`](BELOW.md). This file describes an earlier attempt; its open statement is not used there.*

**No bound below 4n/3 that holds for all stacks is proved in this part.** (Special stacks, such as those with many common links, do get less: `glue_common`.) One statement that would be enough, `SiteLayout`, is open and may be false. [`ATTACH.md`](ATTACH.md) has another one.

Proved in Lean:
- **Layout theorem** (`layout_bound`): an upper bound for two stacks in which some pancakes have a fixed sign.
- **Weight 2** (`mixed_two : Mixed (4/3) 2`): (4/3 + eps) flips for every pancake without a sign and (2 + eps) for every one with a sign, plus C.
- **Reduction** (`restart_layout`): if `SiteLayout` holds, there are delta > 0 and C with P(n) <= (4/3 - delta) n + C for every n. `SiteLayout` is open. It is a definition, not an axiom.
- **Reduction with a fixed weight** (`restart_sites`): the same with `SiteGain (2/3)` in place of `SiteLayout`. This is open too, and also asks for every order.

Files: `Layout*`, `Restart*`. No `sorry`; axioms propext, Classical.choice, Quot.sound; `leanchecker` accepts them.

## The layout theorem
P and Q are stacks of n pancakes; those in S have a fixed sign in Q. A *layout* is
- a set X of pancakes outside S, no two of them neighbours in Q, and
- a set E of disjoint pairs (a, b), a directly above b in Q, both outside X. If a is in S it lies the same way up in P and Q; if b is in S it lies the other way up.

A *bad quartet* is x a b y in a row in Q with x, y in X, (a, b) in E, a or b in S, b directly below x in P and a directly below y in P.

For every eps > 0 there is C such that P can be turned into Q (pancakes outside S may end either way up) with at most
**2n - |X| - |E| + (bad quartets) + eps n + C** flips.

*Proof.* As for 4/3 (Qin, Sun, Wang), with two changes.
1. Q is cut into blocks: the pairs, and every other pancake outside X alone. A lone pancake is made a pair with a *dummy*; between two blocks without a pancake of X stands another dummy.
   Now Q is a line of triples x y z, for which `target_plan` holds without change (`Kind`, `LayoutData`). Signs go into the choice of the dummy's side (`idP`, `idM`).
2. Every dummy is linked to one neighbour in both stacks all the time. `glued_joining` removes these links one after another from the joining lemma, so a dummy costs nothing. `Burnt.reach_flat` erases the dummies from every state.

The start side (`lay_input_plan`) has three kinds of rows: two cuts for a pair, four for two pairs that are exchanged, one for a pancake alone. Two pairs with a sign can't be exchanged; this is the bad quartet.

## Weight 2
The theorem is used for (P, Q) and for (P turned over, Q), which costs one flip more and changes all signs. The two best layouts together keep at least 4u/3 - 10/3 links, u = n - |S| (`two_views`).
This is a statement about words in three letters. The word is read from its end; the best values for six ways to stand form a profile. Up to a shift 48 pairs of profiles occur. The table is in `LayoutWeight`, and Lean checks each step (`table_ok`).

## The open statement `SiteLayout`
There is eta > 0, and for every theta > 0 there are B and D, such that all stacks P and Q of n pancakes have *sites*:
 - A site is a list of rows with at most B cuts in all. No link of P is cut twice. At most theta n + D links of P may be left out first; the sites need not work on the uncut P.
 - The sites work in every order.
 - T is a stack with the contacts and with the links that no site cuts, except those left out first. The directions of the pieces of T may be chosen.
 - T and Q are read as stacks of blocks, with a layout (X, M).
 - eta n <= 4n/3 - |contacts| - 2 (rows) - [2 (blocks) - |X| - |M| + (bad quartets)] + D (c + 1), where c is the number of common links of P and Q.

If the contacts are links of Q, there are n - |contacts| blocks (`read_blocks`). The last line then says eta n <= |contacts| + (|X| + |M| - bad quartets) - 2n/3 - 2 (rows) + D (c + 1).

`SiteGain w` is the older form with a fixed weight: no links may be left out, and a block of k pancakes counts (k - 1)/3 - w. It was not shown in Lean that `SiteGain (2/3)` implies `SiteLayout`; both are proved to be enough.

*Doubt.* "In every order" is a strong demand. In random stacks most long rows that were tried can be blocked by other sites done first. This is computed, not a refutation. A version with sites in boundedly many classes would be weaker.

## The proof of the reduction
1. **Few extra flips** (`go_near`). T is given: any stack with the kept links and the contacts. P can be turned into T with |contacts| + 2 (rows) + c0 (links left out) + eps n + C flips; c0 does not depend on eps or B.
   - *Schedule* (`exists_good`). Every site gets a random class out of m, and every link is cut with probability 1/K. For a fixed set of finished sites, the piece of a pancake then has mean length at most 2K (`reach_mean`).
     A site is given up if it is in one of the last classes, if one of its links is cut, or if it shares a piece with another site of its class. This happens rarely if m is large after K (`exists_colour`).
     A site that is given up has all its links of P removed, not kept. So the pieces only get shorter, and the other sites still work.
   - *Glue* (`short_joining`). The links that P and T share are glued one after the other, together with the plan. Then `joining_phases` applies to the rest. Without this step the cost would be about n.
     Some common links are given up so that the contacts lie in short blocks (`run_blocks`).
2. **Layout** for the blocks of T and Q (`sites_value`).
3. **Common links.** If c >= kappa n, no sites are needed: gluing the common links saves at least (2/3) c, by `mixed_two`. If c < kappa n, the term D c is less than a quarter of eta n.

## What is not used
No bound on how many sites meet a common piece, no conflict graph, and no condition on the plan behind the layout: that one starts again from T.
