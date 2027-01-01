# The average number of flips is n + o(n)

**Theorem** (`average`, `average_burnt` in [`Average.lean`](lean/PancakeBounds/Average.lean)). Let A(n) be the average, over all n! stacks of n pancakes, of the least number of prefix flips that sort the stack. Then A(n)/n goes to 1. The same holds for burnt pancakes, with the average over all 2^n n! burnt stacks.

`almost_all`: for every eps > 0 the share of the stacks that need more than (1 + eps) n + C flips is at most C/n, with a C that depends on eps only.

Both rest on a statement about single pairs of stacks.

**Theorem** (`sparse` in [`Sparse.lean`](lean/PancakeBounds/Sparse.lean)). For every eps > 0 there are R and C such that any two burnt stacks P, Q of the same n pancakes are at most (1 + eps) n + C u + C flips apart. Here u is the number of pancakes at which a closed walk of at most R steps starts and ends, in the graph that joins neighbours in P and neighbours in Q (`Clear` is the opposite). No step of the walk may undo the step just before it. The last step is not compared with the first one, so the walk may go out along a tail and come back along the same tail. Forbidding that too would give a smaller u; that version is not proved here. The sides of Q are respected.

**What was known.** Y. Li, *The diameter and mean distance of the burnt pancake graph* ([Hexagon preprint 2612.10214](https://hexagonmath.org/2612.10214), 28 December 2026) proves more than the theorem at the top. For burnt pancakes the average is n + n/log₂ n + O(n log log n/(log n)²), which settles a conjecture of Cibulka, and the end of Section 8 there gives the same upper estimate for ordinary pancakes. That preprint is a few days older than this proof. We found it on 2027-01-01, when our proof was finished, and did not use it. So the result on the average is Li's. What this folder adds is a separate proof in Lean, and the statement `sparse` about single pairs of stacks.

Before that, J. Cibulka, *On average and highest number of flips in pancake sorting* (Theoretical Computer Science 2011, [arXiv 0901.3119](https://arxiv.org/abs/0901.3119)), has n - O(1) and 17n/12 + O(1) as bounds for the average, and n + Omega(n/log n) and 7n/4 + O(1) for burnt pancakes; he conjectured n + Theta(n/log n) for burnt pancakes.

The proof uses two tools from Qin, Sun and Wang ([arXiv 2612.29200](https://arxiv.org/abs/2612.29200)), both proved in this folder: batching (their Proposition 9) and joining (their Lemma 3). Nothing published is assumed. Axioms: propext, Classical.choice, Quot.sound.

This says nothing new about the worst case P(n). The constants are not computed, and o(n) is not made explicit.

## What to read to trust the statement

`flips` and `SortsIn` in `Basic.lean`; `allStacks`, `cost` and `avg` in `Average.lean`. For burnt pancakes: `Stack`, `Full`, `SReach` in `FourThirds.lean`, `sorted` in `Burnt.lean`, and `burntStacks`, `burntCost`, `burntAvg` in `Average.lean`. `mem_allStacks`, `card_allStacks`, `mem_burntStacks` and `card_burntStacks` confirm that the averages run over all stacks.

## Proof

Every pancake has two ends. A link joins two ends that touch. P and Q are closed up to rings, so every end e has a partner mp e in P and a partner mq e in Q.

**1. Rows along alternating cycles** (`SparseRing`, `SparseRows`). Put r = mq mp: cut the link at e in P, join the freed end to its partner in Q, and stand at the next cut. An end e and mp e never lie on the same cycle of r. So all ends can be given one of two sides, with mp and mq changing the side (`exists_side`), and every alternating cycle of P and Q gets one direction. Every link of P then belongs to one end e of the first side.
Put a mark on every end with probability 1/K. A row starts at every mark of the first side and visits e, r e, r² e, ... until the next mark, a pancake that is not clear, the closing link of a ring, or B visits. Different rows have different cuts, every cut is a link of P, and every contact is a link of Q.

**2. A row can be carried out at any time** (`own_walk`, `arc_own`). Suppose some other rows have been carried out, and two cuts of a row lie on one piece with at most R₀ pancakes. A shortest path in the piece leads from one cut to the other; go back along the row. This is a closed walk of at most R₀ + 2B steps. It has no step back where the two parts meet, because there the row uses a link of Q that the row itself has still to make. So the pancakes of the row are not clear, against the choice of the row. Hence the cuts lie on different pieces, and then the row works (`works_apart`).

**3. Short pieces** (`PieceMean`). Cut every link with probability 1/K'. Then the piece of a given pancake has on average at most 2K' pancakes, whatever matching of the ends the links form. Walk through the pancakes, in at one end and out at the other: no link is used twice, and each is cut with probability 1/K'.

**4. Schedule** (`exists_fine`). Give every row one of m random classes. With 3, all but a small share of the rows lie on short pieces when their class comes and meet no other row of their class.

**5. Count** (`near`, `sparse`). By batching and joining, the scheduled rows lead from P to Q with about one flip for every contact, at most two for every row, and a constant number for every link of P that is not cut by a row. There are at most n contacts and about 2n/K rows. A link is not cut only if none of the B ends before it has a mark, which has probability (1 - 1/K)^B, or if one of them is bad; there are at most B (2u + 4) of the second kind. Choose first K, then B, then the rest.

**6. Random stacks have few short cycles** (`SparseCycle`, `SparseCount`). Fix Q. If a is on a short closed walk, then a short walk leads from a to some c with this property: a closed walk starts at c with a step in Q, does not meet c on the way, and comes back to c with a step in P (`extract`; neither P nor Q alone has a closed walk). For given forms of the walks and given c, the order P is determined by P without c (`cyc_inj`): follow the walk from c to its last place y before c; it never uses c, so it can be followed in P without c; then c has to be put next to y. So at most (n - 1)! of the n! orders have this cycle at c. Summing over c and over the forms, the average of u is at most a constant that depends only on R (`unc_sum`).

**7. Lower bound** (`reach_ge`). A flip breaks at most one link. A link of P that is also a link of Q makes its pancakes lie on a closed walk of two steps, so by 6 there are O(1) of these on average. Hence the average is at least n - O(1).
