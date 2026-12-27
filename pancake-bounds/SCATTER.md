# Pairs of stacks with few short cycles

**This is not a bound for all stacks.** It covers pairs P, Q in which a fixed share of the pancakes is far from short cycles.

`theoremA`: for every theta > 0 there are R, delta > 0 and C, such that for all full stacks P, Q of the same n pancakes: if at least theta n pancakes are clear, then at most (4/3 - delta) n + C flips lead from P to a stack with the order of Q.

- *Clear* (`Clear P Q R a`): take P and Q as lines of pancakes and join neighbours. No closed walk of at most R steps without a step back starts at a. A pair of neighbours that P and Q share counts as a cycle of length 2. If no cycle at all lies within distance R of a, then a is clear.
- The signs of Q are free (`Turned ∅`). `theoremA_flips` is the same for prefix flips of stacks without signs.
- delta is absurdly small and was not computed.
- `scattered` is an older version: all but eta n pancakes are free, with absolute constants.

No `sorry`; axioms propext, Classical.choice, Quot.sound; `leanchecker` accepts every `Scatter*` module.

## Proof
p is the next pancake in P, q the next one in Q. A row starts at z and goes z -> p q^(+-1) z.
1. **From rows to flips** (`core`). Take rows of bounded length whose pancakes are free and pairwise more than 12 places apart in Q. Then the cost is at most 4n/3 - val/3 + 3 (rows) + eps n + C. Here val is the sum of e(gap) over the gaps in Q between used places, and e = 0, 1, -1 for gaps 0, 1, 2 mod 3.
2. **Background** (`Oc`, `sig`). Rows that always step up start at random places with density 1/K. A new place then adds 3 `gn` to val, which depends on the two gaps next to it.
3. **Steered rows** (`Gs_mean`). Rows of length 100 choose each step up or down, the better one for the background. This gives at least N/10 - 5 on average, more than the 3 which a row costs.
4. **Choice** (`pick`, `pick_in`). Steered rows that come near each other get different colours, and the best colour is used. The other losses are of second order in 1/K.
5. **Share** (`scale`, `share`). The number of free pancakes falls when the radius grows. At some radius it is nearly constant, so the loss at the border is small.
6. **Walks** (`word_inj`, `clear_free`). Different short words are different elements of the free group, so a clear pancake is moved to different places by them, except near the ends of the stacks.
