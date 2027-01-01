# Pairs of stacks with few short cycles

**This is not a bound for all stacks.** It covers pairs P, Q in which a fixed share of the pancakes is far from short cycles. (A bound below 4n/3 for all stacks is proved in another way: [`BELOW.md`](BELOW.md).)

`theoremA`: for every theta > 0 there are R, delta > 0 and C, such that for all full stacks P, Q of the same n pancakes: if at least theta n pancakes are clear, then at most (4/3 - delta) n + C flips lead from P to a stack with the order of Q.

- *Clear* (`Clear P Q R a`): take P and Q as lines of pancakes and join neighbours. No closed walk of at most R steps without a step back starts at a. A pair of neighbours that P and Q share counts as a cycle of length 2. If no cycle at all lies within distance R of a, then a is clear.
- The signs of Q are free (`Turned ∅`). `theoremA_flips` is the same for prefix flips of stacks without signs.
- delta is absurdly small and was not computed.
- `scattered` is an older version: all but eta n pancakes are free, with absolute constants.

No `sorry`; axioms propext, Classical.choice, Quot.sound; `leanchecker` accepts every `Scatter*` module.

To trust the statement, read `flips` in `Basic.lean`, `Stack` and `Full` in `FourThirds.lean`, and `Below`, `Step`, `Walk` and `Clear`.

## Proof
p is the next pancake in P, q the next one in Q. A row starts at z and goes z -> p q^(+-1) z.
1. **From rows to flips** (`core`). Take rows of bounded length whose pancakes are free (up to a radius that depends on eps and on the length of the rows) and pairwise more than 12 places apart in Q. Then the cost is at most 4n/3 - val/3 + 3 (rows) + eps n + C. Here val is the sum of e(gap) over the gaps in Q between used places (the pancakes of the rows without the last one of each row; Q is read as a circle), and e = 0, 1, -1 for gaps 0, 1, 2 mod 3.
2. **Background** (`Oc`, `sig`). Rows that always take the exponent +1 (the next pancake below in Q), N₀ steps long, start at random places with density 1/K. A new place then adds 3 `gn` to val, which depends on the two gaps next to it.
3. **Steered rows** (`Gs_mean`). Rows of length 100 choose each step up or down, the better one for the background. This gains at least N/10 on average (N = 100). After 2 for the ends of the row and 3 for its cost, N/10 - 5 = 5 is left; meeting the background takes at most 1 more.
4. **Choice** (`pick`, `pick_in`). Steered rows that come near each other get different colours, and the best colour is used. The background rows cost 3/K for each pancake. This is small against the gain because these rows are long (N₀ steps). Long gaps are rare, and rows that come too near each other are of second order in 1/K.
5. **Share** (`scale`, `share`). The number of free pancakes falls when the radius grows. At some radius it is nearly constant, so the loss at the border is small.
6. **Walks** (`word_inj`, `clear_free`). Different short words are different elements of the free group, so a clear pancake is moved to different places by them, except near the ends of the stacks.
