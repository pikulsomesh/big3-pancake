# Computer tests of the Big-3 sorting conjectures

Question (Sawada and Williams 2016): can the **minimum** number of flips that sorts a stack, using only the flips A, B, C of the top n, n − 1, n − 2 pancakes, be computed in polynomial time, for plain and for burnt pancakes?

The bounds that are proved are in [../THEOREM.md](../THEOREM.md) (plain) and [../BURNT_BOUNDS.md](../BURNT_BOUNDS.md) (burnt). This folder tests what is left, the exact minimum.

**This does not settle either conjecture.** We found no polynomial formula that survives testing, and no hardness proof. Each statement below is marked *proved* (short argument here, checked by a second Claude and reviewed by the author of this repository, not by an independent expert), *computed* (exact, for the sizes listed) or *lead* (an idea, not checked).

The statements marked *proved* in sections 2, 4 and 5 are also machine-checked in Lean, see [../lean/](../lean/README.md).

## 1. Exact distances (computed)

Breadth-first search over all stacks. Largest distance:

| n | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| plain | – | 4 | 8 | 12 | 15 | 21 | 27 | 35 | 42 | 50 | 59 |
| burnt | 6 | 11 | 17 | 23 | 32 | 43 | 55 | 69 | – | – | – |

The plain values for n = 4 to 8 agree with section 3 of the main report. The number of stacks at each distance is in `results/distances.txt`.

## 2. One model for both versions (proved)

Put the stack on a circle with a head at a gap. Flips number 1, 3, 5, … move the head left, and flips 2, 4, 6, … move it right: A by 0 cells, B by 1, C by 2 while swapping the two pancakes it crosses. Unroll the circle. Let m_x be the net number of times the head crosses pancake x to the left, M = Σ m_x, and T the number of flips.

- The head ends at −M.
- The pancake that ends i-th from the top ends at cell −M + i − 1 + n·m_x if T is even, and −M − i + n·(m_x + 1) if T is odd.
- A burnt pancake has changed sides exactly when m_x + T is odd.

*Why.* Reading the circle from the head, away from the next move, gives the stack; checking A, B, C one at a time gives the head rule. Each crossing moves the pancake to the other end of the reading order, which gives the cell formula. A flip turns every pancake except those the head crosses. `head_model.py` also checks all of this on 20,000 random flip sequences.

**So burnt sorting is plain sorting with the parity of every m_x prescribed, relative to the parity of T.** So there are two cases to solve, T even and T odd. A method that solves the problem for given parities solves both versions.

## 3. What does not work (computed)

- **Sweeping one way only.** Some stacks have no shortest sort in which C is used only at odd steps, or only at even steps. The plain version first fails at n = 5 (1 2 4 5 3 needs 6 flips, one-way 7), the burnt version at n = 3 (−2 3 1 needs 4, one-way 5). The gap reaches 16 flips at n = 10 (plain) and 14 at n = 7 (burnt).
- **Small feature sets.** On a line, with the head starting at the right end, none of six natural feature sets decides the cost (`line_features.cpp`). The closest is the multiset of pairs (left moves needed, right moves needed) when the head finishes at the left end. Of the classes with more than one member, it fails for 0 of 7 at n = 4, 1 of 43 at n = 5, 15 of 255 at n = 6, 156 of 1,668 at n = 7, 1,493 of 12,162 at n = 8 and 15,035 of 100,002 at n = 9. A pattern seen only at n = 4 would have looked exact.

## 4. Sweeps on a line

A left sweep multiplies by adjacent swaps in decreasing order, each used at most once. A right sweep uses increasing order.

- **The order of the sweeps does not matter for what can be reached (proved, for sorts without wasted swaps).** With u_i the generators of the nilCoxeter algebra, A(x) = (1 + x·u_{n−1})⋯(1 + x·u_1) describes a left sweep, and these commute with each other (Fomin and Stanley). A right sweep is (1 + x·u_1)⋯(1 + x·u_{n−1}) = A(−x)^{−1}, because u_i² = 0. So all of them commute. All coefficients in these products are nonnegative when written with positive variables, so a target is reachable exactly when its coefficient is not zero. The same argument shows that the possible numbers of swaps per sweep do not depend on the order either. Checked for every order of up to 5 sweeps at n ≤ 5, 4 at n = 6 and 3 at n = 7.
- **Wasted swaps never reach more** in a given number of sweeps (computed, n ≤ 5, up to 5 sweeps).
- **Left sweeps only:** k sweeps are enough exactly when no pancake needs more than k moves to the right (computed, n ≤ 6 with k ≤ 4 and n = 7 with k ≤ 2; this is a standard kind of statement).
- **A test by Schubert polynomials.** A target w is reachable with p left and q right sweeps, without wasted swaps, exactly when the double Schubert polynomial of 1^m × w (m ≥ max(p, q)), with y replaced by −y and all variables except x₁…x_p, y₁…y_q set to 0, is not zero. The thread on the plain conjecture suggested this. It follows from the product formula for double Schubert polynomials together with the order result above. *Computed:* the two sets agree for all targets in the nine cases listed in `results/schubert_test.txt` (n = 3, 4, 5, up to three sweeps).
- **Exchange property (computed).** For two left and two right sweeps, the possible numbers of swaps per sweep satisfy the M-convex exchange property for every target at n = 3, 4, 5. This is expected, since double Schubert polynomials have this property ([Castillo, Cid-Ruiz, Mohammadi, Montaño](https://arxiv.org/abs/2109.10299)).
- **Lead.** For ordinary Schubert polynomials, deciding whether a coefficient is nonzero is polynomial ([Adve, Robichaux, Yong](https://arxiv.org/abs/1810.10361)). If that carries over to double Schubert polynomials, the least number of sweeps on a line is computable in polynomial time. We have not checked that it does.

## 5. What is left: the number of carries

Within a sweep, moving one pancake past one or more others is one *carry*. The time of a full sweep on a line is 2·(number of pancakes) − 2·(number of carries), up to a constant at the ends. So for a fixed number of sweeps the task is to **maximise carries**. This is the part that resists:

- With left sweeps only and no wasted swaps, each pancake gets at most min(L, k − R) carries in k sweeps, where L and R are the left and right moves it needs (proved: in one sweep it is carried at most once, and not if it is also passed). The sum of these bounds is not always reached. It already fails at n = 3, k = 2 for 3 2 1 (bound 3, truth 2). At n = 4, k = 2 it fails for exactly four targets: 1 4 3 2, 3 2 1 4, 3 4 1 2 and 4 3 1 2. For 3 4 1 2 the bound is 4 and the truth is 2.
- With both kinds of sweep the best number of carries depends on their order (n = 4: 4 of 20 targets for one sweep each way).

One can state it as a colouring problem: give each pair that must cross a sweep number, so that a pancake is passed at most once per sweep and never both passed and carried in one sweep, with order conditions on triples, using as many (pancake, carrying sweep) pairs as possible. Colouring problems of this type are often hard in general. That is a hint and nothing more.

## 6. Signs of hardness

- **Separate gadgets do not interact on a line (computed).** If a target splits into two side-by-side blocks, the cost of passing through from right to left is exactly the sum of the block costs plus 1, for all targets and all splits into blocks of size at least 2 with n = 4 to 8. So a reduction cannot rest on independent blocks. It has to use pancakes that travel across the gadgets, or the choice of the numbers m_x.
- **Lead.** If the head crosses every point of the circle at most k times, the history at one point has about n^O(k) possibilities, which suggests a polynomial method for each fixed k. Hardness would then need sorts with many sweeps.
- Shortest sorting by a walking robot that swaps boxes is a related problem that is polynomial on trees and NP-complete on planar graphs ([Graf 2015](https://link.springer.com/chapter/10.1007/978-3-662-48350-3_54)). Its moves are different, so it proves nothing here.

## 7. Files

`./check.sh` rebuilds everything and repeats the main checks at small sizes in under a minute. The last run is in `results/check.txt`.

| file | what it does |
|---|---|
| `exact_distances.cpp` | all exact distances; `exact_distances n burnt [dumpfile]`, one byte per stack (n = 13 plain needs 6.2 GB of memory) |
| `head_model.py` | tests section 2 |
| `one_way_only.cpp` | section 3, one-way sorts (needs the dump file) |
| `line_features.cpp` | section 3 feature sets, section 6 blocks, targets with exactly two shortest sorts |
| `schubert_test.py` | section 4, sweeps against double Schubert polynomials |
| `sweep_orders.py`, `one_way_sweeps.py`, `carries_by_order.py` | sections 4 and 5 |
