# Bounds for the pancake number, in Lean

`P n` is the largest number of flips that a stack of `n` different pancakes can need.

Except for the burnt pancake bound, the average, the rate of repeated stacks, the cost of piles of stacks, and the files `Game*`, `Restart*`, `Layout*`, `Scatter*`, `Attach*`, `RowLinks*`, `RowLoss*`, `RowSplit`, `Shape*`, `Adapt*`, `Transfer*`, `Three*` and `BelowFourThirds`, which are our own and build on Qin, Sun and Wang, the results below belong to the people named; this folder contains machine-checked proofs of them. We have not established that our own results are new. Two of them are known in a stronger form from a preprint of Y. Li of 28 December 2026: the average, and the burnt pancake bound (see the table).

**Paper:** Somesh Mohapatra, "Pancake sorting with fewer than 4n/3 flips", preprint (2027, not refereed), [doi.org/10.5281/zenodo.25875757](https://doi.org/10.5281/zenodo.25875757). Files: [`paper`](paper/README.md).

## What is proved

| Lean theorem | Statement | Source |
|---|---|---|
| `P_upper` | 3 P(n) ≤ 5n + 5, every n | W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal*, 1979 |
| `below_four_thirds` | there are δ > 0 and C with P(n) ≤ (4/3 − δ) n + C, every n; δ is not computed and is extremely small | ours, built on the joining lemma and the plan of Qin, Sun and Wang; reviewed by the author of this repository, not by an independent expert or referee; see [`BELOW.md`](BELOW.md) |
| `four_thirds` | for every ε > 0 there is a C with P(n) ≤ (4/3 + ε) n + C, every n | Qin, Sun and Wang, *A Four-Thirds Upper Bound for Pancake Sorting*, [arXiv 2612.29200](https://arxiv.org/abs/2612.29200) |
| `burnt_upper_5_3` | for every ε > 0 there is a C with burnt(n) ≤ (5/3 + ε) n + C, every n | our proof, built on the joining lemma of Qin, Sun and Wang; **a better bound is known**, 3n/2 + O(n/log n) by Y. Li, [Hexagon 2612.10214](https://hexagonmath.org/2612.10214); see [Burnt pancakes](#burnt-pancakes) |
| `average`, `average_burnt` | the average number of flips over all stacks of n pancakes is n + o(n), ordinary and burnt | Y. Li, [Hexagon 2612.10214](https://hexagonmath.org/2612.10214), with a sharper error term; the proof here is separate and builds on two lemmas of Qin, Sun and Wang; see [`AVERAGE.md`](AVERAGE.md) |
| `copy_rate` | many copies of one stack have a flip rate; the best rate per pancake of a stack of n pancakes converges to its supremum L*, with 13/12 ≤ L* ≤ 4/3 and L* ≤ liminf P(n)/n | ours, short; the numbers 13/12 and 4/3 come from the two theorems around it; see [`COPY-RATE.md`](COPY-RATE.md) |
| `pile_cost`, `atop_cost`, `P_add`, `liminf_ge` | a pile of stacks wastes at least a third of what its parts waste on their own, up to small terms; P(m + n) ≥ m + n + (P₀(m) − m)/2 − o(m + n); liminf P(n)/n ≥ 1 + (limsup P₀(n)/n − 1)/3 (`liminf_ge` for L*, and L* ≤ liminf P(n)/n is `Lstar_le_liminf`), where P₀ is the worst case over stacks without neighbours that are consecutive numbers | ours; see [`SUMS.md`](SUMS.md) |
| `P_converges_iff`, `groups_third` | P(n)/n converges exactly when for every ε > 0 there is a C with k P(m) ≤ P(km) + ε km + Ck for all k, m; whether this holds is **open**; proved is the same line with (P₀(m) + 2m)/3 in place of P(m) | ours, short; see [`CONVERGENCE.md`](CONVERGENCE.md) |
| `P_lower` | P(n) ≥ 13 ⌊(n − 2)/12⌋, every n | Daniil Shapko, *A 13/12 Lower Bound for Pancake Sorting*, [hexagon 2612.01895](https://hexagonmath.org/2612.01895v1) |
| `P_lower_linear` | 13n ≤ 12 P(n) + 169, every n | the same |
| `le_P_self` | P(n) ≥ n, n ≥ 4 | folklore |
| `P_le_two_mul_sub` | P(n) ≤ 2n − 3, n ≥ 2 | folklore |
| `P_mono` | P(n) ≤ P(k) when n ≤ k | folklore |

`P_bounds` puts the bounds 5/3 and 13/12 together:

```lean
theorem P_bounds (n : ℕ) : 13 * n ≤ 12 * P n + 169 ∧ 3 * P n ≤ 5 * n + 5
```

Nothing published is assumed.

## What is not proved here

- **A useful constant below 4/3.** `below_four_thirds` only says that some δ > 0 exists. The files `Game*`, `Restart*`, `Layout*` and `Attach*` contain tools, and theorems of the form "if this open statement is true, then the constant is below 4/3", from earlier attempts. Those open statements are not proved, may be false, and are not used in `below_four_thirds`.
- **Convergence of P(n)/n.** `copy_rate` is about copies of one stack. Its limit L* may be smaller than the limit inferior of P(n)/n. `P_tendsto_iff` says when P(n)/n converges to L*; whether it does is open. `liminf_ge` bounds the limit inferior from below by the cost of stacks without consecutive neighbours, but leaves a gap; see [`SUMS.md`](SUMS.md). [`CONVERGENCE.md`](CONVERGENCE.md) says exactly what is missing.
- **An explicit constant for 4/3.** `four_thirds` only says that some C exists for each ε; the C of the proof is not computed. For an explicit bound use `P_upper`.
- **Shapko's exact constant.** His abstract states P(n) ≥ n + ⌊(n + 17)/12⌋ for n ≥ 11, and one more for n = 30. Ours has the same 13/12 but a weaker constant.

## What to read to trust it

Lean checks the proofs. A reader only has to check the statements and the short definitions `flip`, `flips`, `SortsIn` and `P` in [`Basic.lean`](lean/PancakeBounds/Basic.lean). A stack is a list with the top pancake first, and the pancakes are 0, …, n − 1. `P n` is defined as the least m such that every stack can be sorted with at most m flips. `exists_worst` shows that some stack really needs that many.

## The upper bound

Neighbouring sizes count as touching in a circle, so n − 1 and 0 also match. The measure is S = 5·(touching pairs) − 2·(runs of touching pancakes). As long as the stack is not one run, some 1, 2 or 4 flips raise S by at least 3 per flip. One full run has S = 5n − 7, and 4 more flips sort it.

Where there is room to spare:

- **None:** one flip that joins two single pancakes (gain 3), and the four-flip rounds (gain 12).
- **Some:** one flip that joins a single pancake to a run gains 5, and one that joins two runs gains 7. The two-flip rounds gain 7 where 6 is needed.
- These two tight cases together force 5/3 for any measure of this form.

## The lower bound

The bad stack is one pancake, then m shifted copies of Shapko's block `1 9 3 6 12 4 7 10 2 8 11 5`, then one more pancake.

1. Each flip makes one new contact, which has two sides. Every side belongs to at most one block. A block is charged for each of its sides on a contact that is later broken. Adding up gives 2·(flips) ≥ 24m + (all charges).
2. If every block is charged at least 2, then there are at least 13m flips.
3. A block charged at most 1 has charge exactly 1. All flips inside it then happen in one go, there are 13 of them, and leaving the block out gives a sorting of the stack with m − 1 blocks. Induction finishes the proof.

Step 3 needs a finite check of one block. With everything outside the block written as 0, there are 10,486 states with charge at most 1. Of these, 10,370 can never lead to the sorted stack, and 116 can. The lists are produced by [`gen_lower.py`](gen_lower.py) and checked again by Lean's kernel, without `native_decide`.

The way steps 1 to 3 are organised was worked out from the abstract of Shapko's paper and from the description of his method in [long-mathematics/sorting-theory](https://github.com/long-mathematics/sorting-theory/tree/main/pancake), because his full text could not be opened from our environment. The details may differ from his. A separate Lean proof of the weaker 14/13 bound is in [somethingnew179/pancake-sorting](https://github.com/somethingnew179/pancake-sorting). No code from either repository is used.

## The upper bound 4/3

`four_thirds` (in `FourThirdsProof.lean`) is Theorem 1 of Qin, Sun and Wang. The theorem and the plan of the proof are theirs. It has three parts: `batching` (their Section 6), `joining` (Section 5) and `fourThirds_of_joining` (Sections 3 and 4). The Lean proof was written from our notes on the paper, so details differ from theirs.

The theorem `copies` and the file `Plans` are not used in it; they belong to a variant of our own. `Rows`, `Copies` and `Plans` were written before we had read the paper in full, so their proofs are our own.

- **Rows** (`Rows.lean`). A row visits places to be cut, one flip each, and every flip puts the pancake just freed onto the next one it should touch. `row_works`: take a row with at most one link between its cuts, where a link says that two cuts are the two ends of one uncut piece. The cuts can be arranged in the stack so that the link is respected and the row works in at least one direction, unless the link joins two pancakes that the row itself should put together. This is their Lemma 5, with a proof of our own. `run_real`: on a real stack whose cuts lie as in such an arrangement, the row takes at most one flip per cut, makes all its contacts, and leaves the uncut pieces between the cuts intact. The contacts include the first one, made by whatever pancake was on top before the row.
- **Copies** (`Copies.lean`). `copies`: take any sequence of rows with at most three cuts each, each able to run alone. The pieces of M copies can then be placed so that all copies run one after another with no extra flip, that is, with at most one flip per cut, for every M. Here a piece is a block of cuts that lie next to each other, not an uncut run of pancakes as above. The proof adds one row at a time and uses a table of 30 cases, written by [`gen_copies.py`](gen_copies.py) and checked by Lean.
- **Plans** (`Plans.lean`). A plan fixes which cuts are made together in rows. `plan_good`: in one family of plans, with rows of one to three cuts, every next row can be carried out at any time, in a direction fixed in advance, and it is a row as in the copies lemma. None of the contacts it is to make is there already (`plan_contact`). The only condition is that within an interval some rows are performed from left to right. This is about the pattern of links on a line of letters, as defined at the top of the file; the step from there to real stacks is not in Lean. The family and the idea of the proof come from the project's own notes, not from the paper. It is not shown that plans of this family reach 4/3 or anything better.
- **Batches** (`Tiles.lean`, `Batch.lean`). `exists_ends` and `batch` are Lemmas 11 and 12 of the paper, without its explicit bounds and without the flips that prepare the placement. `batch`: for every row that works, with any number of cuts, there is a number N such that any number of copies of it can be placed in at most N segments, each made of copies of one block of cuts, so that all copies run one after another with no extra flip. The proof follows the paper, except that the place to add tiles in Lemma 11 is found by linear algebra instead of a cycle in a graph. N depends on the row; there are finitely many patterns with at most R cuts, and `BatchingProof.lean` goes through them one by one.
- **Counting orders** (`Box.lean`, `Orders.lean`). The counting half of Lemma 13 of the paper, for orders without signs. `Box.sparse`: a set of r-tuples that contains no full grid is small. `Orders.rich`: for all but a share 2^(-Dn) of the orders of the pieces, and for every colouring of the rows (later: which pieces are turned over), many rows of one colour fill a grid. `Orders.batches`: such a grid gives many batches of rows whose pieces stand in separate columns, in some order of the columns, and each column in a prescribed order. `BatchingProof.lean` uses this.
- **Statements** (`FourThirds.lean`). Definitions of signed stacks, links, rows and plans, and the three statements into which the rest of the proof is split: `Batching` (Proposition 9 of the paper), `Joining` (Lemma 3) and `FourThirds` (Theorem 1). All three are proved, in the files named in the next items. Proved in this file: `run_realizes`, what a row does to the links of a stack.
- **Proposition 9** (`Moves` to `BatchingProof`). `batching : Batching` is Proposition 9 of the paper, with nothing assumed. Take a plan with at most M classes of rows, each row with at most R cuts, where all cuts are different links that are there at the start, every row works when its class begins, and the rows of one class use different pieces. For every ε > 0 and every large enough n, some stack with the starting links reaches a stack with the final links in at most (number of cuts) + εn flips. Like the paper, the proof counts stacks and carries out many rows at once. In our version the count runs backwards: if few stacks are bad after a batch of rows, then few are bad before it, because a stack before the batch can be recovered from the stack after it and a short code.
- **Lemma 3** (`JoinStacks` to `Joining`, `JoiningProof`). `joining : Joining` is Lemma 3 of the paper (Section 5), with nothing assumed. It gets from one given stack to another, when each of them comes with a plan. `batching_joining : Batching → Joining` derives it from Proposition 9, and `joining` puts the two together. The theorem is due to Qin, Sun and Wang. The proof follows their outline: rows on a clock, joins that lie on no short cycle, blocks of joined rows, and a few discarded blocks. It was written from our notes on the paper, so details may differ from theirs. One difference is known: where the paper chooses at random, start times and discarded blocks are chosen one at a time, always at least as good as the average.

- **The two plans and the count** (`PlanBasic` to `PlanMain`). `fourThirds_of_joining : Joining → FourThirds`. The target is read as triples x y z. The middle stack keeps the pairs y z of the target and the pair of every x with the pancake after it in the input. All but a small share of the triples keep both, so a stack of n pancakes needs about 2n − 2n/3 flips.
  - `works_of_arrangement`, `works_direction`: a row works on a real stack if its cuts have at most one link and its contacts are not linked.
  - `input_plan` (Lemma 4): one row of two cuts for each pair y z, and one of four cuts where two pairs are exchanged.
  - `target_plan` (Lemmas 5 to 8): `core_rows` orders the rows on the cycles of the map from each x to the triple it is joined to, `insert_leaf` adds the trees one x at a time without making a second link, and `target_plan` shows that different operations do not disturb each other. How cycles that are blocked on both sides are handled was worked out here from our outline of the paper and may differ from its Lemma 7.
  - `chop`: deleting few arrows leaves only small components.

## Burnt pancakes

`burnt_upper_5_3` (in `BurntFiveThirds.lean`): for every ε > 0 there is a C with burnt(n) ≤ (5/3 + ε) n + C for every n. Two earlier proofs give more: `burnt_upper_27_16` in `BurntBetter.lean` gives 27/16 = 1.6875, and `burnt_upper` in `Burnt.lean` gives 148/81, about 1.827. Here `burnt n` is the least m such that every stack of n burnt pancakes can be sorted, all burnt sides down, with at most m flips. The proof uses Lemma 3 of Qin, Sun and Wang in a form with signs (`batching_joiningS`, and `joining_phases` for 5/3); the plans are our own. A better bound is known: Y. Li, *The diameter and mean distance of the burnt pancake graph* ([Hexagon preprint 2612.10214](https://hexagonmath.org/2612.10214), 28 December 2026) proves that burnt(n) = 3n/2 + O(n/log n), which is best possible up to the error term. Before that the best published bound we know is 2n − 6 for n ≥ 16, by Cibulka (2011). The written proofs are in [`BURNT.md`](BURNT.md) (148/81), [`BURNT-27-16.md`](BURNT-27-16.md) and [`BURNT-5-3.md`](BURNT-5-3.md). To trust the statement, read `rv` in `Rows.lean`, `End`, `Stack`, `Full` and `SReach` in `FourThirds.lean`, and `sorted` and `burnt` in `Burnt.lean`.

## Files in `lean/PancakeBounds/`

| file | content |
|---|---|
| `Basic` | definitions, `P`, simple facts |
| `UpperPotential`, `UpperStep`, `Upper` | the upper bounds |
| `LowerGraph` | the finite graph and the tests |
| `LowerData`, `LowerCheck`, `LowerCheck1` to `4` | generated data and the finite check |
| `LowerWords`, `LowerBlock` | from stacks to words, and removing a block |
| `LowerCount`, `LowerStart` | adding up the charges, the bad stack, the sorted stack |
| `Lower`, `Main` | the lower bounds for `P`, both bounds together |
| `Rows` | rows of cuts, and what they do to a stack |
| `CopiesCheck`, `CopiesData`, `Copies` | the copies lemma and its table |
| `Plans` | a family of plans in which every row can be carried out |
| `Tiles`, `Batch` | many copies of one row with any number of cuts |
| `Box`, `Orders` | most orders contain many batches of rows in separate columns |
| `FourThirds` | statements of the three parts, and basic facts |
| `PlanBasic`, `PlanWorks`, `PlanLine` | when a row works on a real stack, renaming the ends |
| `PlanInput` | the input plan |
| `PlanGood`, `PlanCore1` to `4`, `PlanCore` | the target plan on roots and cycles |
| `PlanInsert`, `PlanTarget` | adding the trees, and the whole target plan |
| `PlanSplit` | cutting a functional graph into small parts |
| `PlanData`, `PlanMain`, `FourThirdsProof` | both plans for given stacks, the count, and the theorem |
| `Moves`, `Pieces` | flips of whole pieces, and undoing them |
| `BatchRun`, `System`, `Drop`, `Step` | carrying out one batch of rows on a real stack |
| `Poor`, `Layer`, `Share` | counting stacks backwards through one batch |
| `Phases`, `Stage` | all rows of one pattern |
| `Pattern`, `BatchingProof` | the finitely many patterns, all classes, and `batching` |
| `JoinStacks` | rows on real stacks: cutting out, gluing, extra links, similar stacks |
| `JoinCount`, `JoinClock` | counting lemmas, balanced start times for two plans |
| `JoinPlan`, `JoinEnds` | the rows of one tick, the free ends of a plan |
| `JoinPairs`, `JoinBlocks` | the joins, blocks of joined rows, walks along a state |
| `BurntPlan`, `BurntCount`, `Burnt` | burnt pancakes: the plan, the count, the theorem with 148/81 |
| `BurntGuard`, `BurntPick`, `BurntBetter` | burnt pancakes: the better plan, the choice of links, the theorem with 27/16 |
| `BurntPhase` | burnt pancakes: joining a plan in phases with single cuts |
| `BurntPieces`, `BurntRound`, `BurntMoves` | plans in phases: pieces, the two classes of a round, the three contacts |
| `BurntPot`, `BurntGame`, `BurntPlay`, `BurntMove` | the potential, and a move for every piece |
| `BurntRounds`, `BurntFiveThirds` | bounded many rounds, the count, the theorem with 5/3 |
| `GameSigns`, `Game` | ordinary pancakes: a one-sided game that would give a constant below 4/3; that it can be played well enough is an open conjecture, see [`GAME.md`](GAME.md) |
| `LayoutInput`, `LayoutData`, `LayoutFit`, `LayoutGlue`, `LayoutCount`, `LayoutUnits`, `LayoutThm` | ordinary pancakes, some with a fixed sign: the layout theorem (`layout_bound`) |
| `LayoutWeight` | some pancakes with a fixed sign: about 4/3 flips for a pancake without a sign and 2 for one with a sign, up to eps n + C (`mixed_two`). For ordinary stacks this is again 4/3, not less |
| `RestartGlue`, `RestartRandom`, `RestartSched`, `Restart`, `LayoutRestart` | ordinary pancakes: one open statement that would give a constant below 4/3, see [`RESTART.md`](RESTART.md) |
| `Attach*` | ordinary pancakes: joining a start plan to a target side that is played as a game in random order (`attach_joining`), and a proof that one **open, unproved** statement (`LocalGain`, or the weaker `PhaseGain`) would give a constant below 4/3 (`attach_restart`, `phase_restart`), see [`ATTACH.md`](ATTACH.md) |
| `RowLinks`, `RowLinksWorks` | ordinary pancakes: when a row of cuts works although uncut pieces join some of its cuts: exactly when for one link (`one_link_iff`), any number of links with disjoint spans (`disjoint_links`), any number in any position, each fitting by itself, whose first cuts are at least three visits apart (`links_work`), and on real stacks when all linked cuts are that far apart (`spaced_works`). Tools only; no new bound follows |
| `RowLoss`, `RowLossData`, `RowSplit` | ordinary pancakes: how many contacts a row loses to its links when the linked slots are `in` on the early visits and `out` on the late ones: cut at no more than `k / 2` places, every part of a row with `k` links works (`split_half`); two links of span three or more on four cuts never block a row (`two_far`), so `k / 3` places are enough if all links are that long and no cut has two (`split_third`). Statements about one row by itself; the finite check in `RowLoss` is done by the kernel, its data come from `gen_two_links.py`. Tools only; no new bound follows |
| `Scatter*` | ordinary pancakes: a constant below 4/3 for pairs of stacks in which a fixed share of the pancakes is far from short cycles (`theoremA`), see [`SCATTER.md`](SCATTER.md) |
| `PieceMean`, `SparseRing`, `SparseOwn`, `SparseRows`, `Sparse` | ordinary and burnt pancakes: two stacks are at most (1 + eps) n + C u + C flips apart, where u is the number of pancakes near short cycles (`sparse`), see [`AVERAGE.md`](AVERAGE.md) |
| `SparseCycle`, `SparseCount`, `Average` | a random stack has few short cycles (`unc_sum`); the average is n + o(n) (`average`, `average_burnt`); almost all stacks need at most (1 + eps) n flips (`almost_all`) |
| `CopyRate` | the flip rate of repeated stacks and its supremum L* (`copy_rate`), the rate of Shapko's block is 13 (`shapko_rate`), when P(n)/n converges to L* (`P_tendsto_iff`), see [`COPY-RATE.md`](COPY-RATE.md) |
| `BlankBasic` to `BlankMain` | if all pancakes outside a set H are blanks, flips with a blank on top before and after are free (`free_blanks`); averages over all orders of independent pieces (`mean_many`, `schedule`), see [`SUMS.md`](SUMS.md) |
| `SumsCount`, `Sums` | the cost of stacks on top of each other (`pile_cost`, `atop_cost`, `P_add`, `liminf_ge`), see [`SUMS.md`](SUMS.md) |
| `Converge` | the open inequality `GroupsAdd` that is equivalent to convergence of P(n)/n (`P_converges_iff`), and what is proved of it (`groups_third`), see [`CONVERGENCE.md`](CONVERGENCE.md) |
| `ShortBlocks`, `ShortBlocksData*`, `ShortBlocksRate` | repeating stacks with short blocks: `k` copies of any block of `n ≤ 7` pancakes are sorted in at most `(5/4) k n + 27` flips, for every `k` (`short_cost`, `short_rate`, `short_best`). One good sorting of a few copies settles a block for every number of copies (`good_cost`, by stacking copies, `cost_atop`); the 5,913 flip lists are found by [`gen_short_blocks.py`](gen_short_blocks.py) and checked by the kernel. Nothing here is about stacks that do not repeat |
| `Shape*` | small lists for `below_four_thirds`: 27 small sets of blocks can be made in every state of a sort, apart from listed patterns (`Shape.Good`), see [`SHAPES.md`](SHAPES.md) |
| `LongInput`, `Mix`, `JoinWindow`, `JoinWinClock`, `JoiningW`, `Transfer*`, `Adapt*` | joining when the rows of an operation are chosen late, and the plan theorem for it, see [`BELOW.md`](BELOW.md) |
| `Three*`, `BelowFourThirds` | layouts with groups of three (`Dat.plan`), the rules (`rules_hold`), the count ([`COUNTING.md`](COUNTING.md)), the assembly and `below_four_thirds`, see [`BELOW.md`](BELOW.md) |
| `Place*` | an earlier version, not used |
| `JoinSide`, `Joining`, `JoiningProof` | one side of the argument, `batching_joining`, and `joining` |

## Checks

- Lean 4.35.0, mathlib commit `56a005855`. No `sorry`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
- Lean's separate `leanchecker` accepts all compiled files, run one module at a time.
- `PancakeBounds.lean` imports all files together and compiles. Compile it again after adding a file: it fails if two files define the same name.
- The files were compiled by calling `lean` directly. The `lake` commands below were not run here, because the download of prebuilt mathlib is blocked in our environment. The four `LowerCheck` files take about a minute together on four cores.

```
cd pancake-bounds/lean
lake exe cache get
lake build
```
