# Sorting with the fewest Big-3 flips (plain pancakes)

**The question.** Sawada and Williams, *Successor rules for flipping pancakes and burnt pancakes* (2016), Conjecture 1: the **minimum** number of flips that sorts a given stack of n pancakes, using only flips of the top n, n − 1 or n − 2, can be computed in polynomial time. Conjecture 2 says the same for burnt pancakes. (Some sorting sequence, not a shortest one, is easy to find. The conjecture is about shortest ones.)

**Status.** Conjecture 1 is **still open**. This note proves an approximate version of it.

> **Theorem.** Let n ≥ 5. For a stack p, let d(p) be the fewest Big-3 flips that sort it, and let M(p) be the fewest swaps of neighbours on the circle that turn p into a rotation or reflection of the sorted circle. Then
>
> 2·M(p) − 1 ≤ d(p) ≤ 2·M(p) + O(n log² n).
>
> M(p) and a flip sequence within the upper bound can be computed in polynomial time.

M(p) is of order n² for typical stacks (computed, not proved: about 0.16 n² for random stacks with n = 200 to 800). For all stacks with M(p) much larger than n log² n, the method is therefore optimal up to a factor that tends to 1. It does not give the exact minimum. The proof was written by Claude and tested by program. A second Claude session re-derived sections 1 to 4, found no gap, and tested them with its own programs. The author of this repository has reviewed it; no independent expert or referee has.

**Lean.** The bounds, and an explicit formula for M(p), are machine-checked in [`lean/`](lean/README.md). The running time is not part of the Lean proof.

What is **proved** is in sections 1 to 4. What is only **computed** is in section 5. What **failed** is in section 6.

## 1. The model

Write A, B, C for the flips of the top n, n − 1, n − 2 pancakes.

Place the stack on a circle with positions 0, …, n − 1 (mod n). *Gap g* is the place between positions g and g + 1. A state is a circle c, an **active gap** g and a sign s = ±. It stands for the stack

- s = +: c[g+2], c[g+3], …, c[g], c[g+1] (read to the right),
- s = −: c[g−1], c[g−2], …, c[g+1], c[g] (read to the left).

In both cases the bottom two pancakes are the ones beside gap g.

**Lemma 1.** The flips act as follows, and each one also changes the sign s.

| flip | effect |
|---|---|
| C | swaps the two pancakes beside gap g; g stays |
| B | g moves by s |
| A | g moves by 2s |

*Proof.* Take s = +, and let the stack be p₁ … pₙ with pₙ₋₁ = c[g], pₙ = c[g+1].
A gives pₙ … p₁, which is the circle read to the left starting at position g + 1. That is the state (g + 2, −).
B gives pₙ₋₁ … p₁ pₙ, read to the left starting at position g. That is (g + 1, −).
C gives pₙ₋₂ … p₁ pₙ₋₁ pₙ. After swapping c[g] and c[g+1] this is read to the left from position g − 1 and ends with c[g+1] = pₙ₋₁, c[g] = pₙ. That is (g, −).
The case s = − is the mirror image. ∎

A state stands for the sorted stack exactly when the circle reads 1, 2, …, n in direction s from the place fixed by g. So sorting means: make the circle a rotation (s = +) or a reflection (s = −) of the sorted one, and bring g to the right gap.

**Travel.** Between two swaps the word alternates A and B, since AA = BB = 1. Starting with sign +, such a word moves g by δ in this many flips:

| δ | odd number of flips | even number of flips |
|---|---|---|
| δ ≥ 2 | 2δ − 3 | 2δ |
| δ = 1 | 1 | 2 |
| δ = 0 | 3 | 0 (no move) |
| δ < 0 | 3 + 2\|δ\| | 2\|δ\| |

For sign −, replace δ by −δ. In particular:

- **(T1)** a move by s or 2s costs 1 flip, the least possible;
- **(T2)** a move by ±1 that ends with the opposite sign to (T1) costs 2 flips;
- **(T3)** a move by δ ≠ 0 with either parity costs at most 2|δ| + 3 flips.

## 2. Lower bound

In a shortest flip sequence no two C are adjacent, because CC = 1. So a sequence with m letters C has at least 2m − 1 flips. Each C is a swap of circular neighbours, and the final circle is a rotation or reflection of the sorted one, so m ≥ M(p). Hence d(p) ≥ 2M(p) − 1. ∎

## 3. Computing M(p)

Unroll the circle to a line. Following every pancake through a sequence of swaps gives a **lift**: integers t₀, …, tₙ₋₁, distinct mod n, where the pancake at position i ends at tᵢ on the line. Put dᵢ = tᵢ − i. Each swap moves one pancake by +1 and one by −1, so Σdᵢ = 0. For a fixed target circle the tᵢ are fixed mod n.

The least number of swaps that realises a lift is its length as an affine permutation (Shi's formula):

  ℓ(t) = Σ over i < j of |⌊(tⱼ − tᵢ)/n⌋|.

There are 2n target circles, so M(p) is the minimum of ℓ over 2n families of lifts.

**Lemma 2.** (a) If some displacements differ by more than n, there are i, j such that replacing tᵢ by tᵢ − n and tⱼ by tⱼ + n strictly lowers ℓ. (b) If all displacements are within n of each other and dᵢ − dⱼ = n, this replacement leaves ℓ unchanged. (Jerrum 1985 has results of this kind for circular swaps. The proof is included for completeness.)

*Proof.* For a pair with dᵢ − dⱼ ≥ n, choose the copy of j with i < j < i + n. In (a), among all pairs with dᵢ − dⱼ > n take one with j − i smallest. In (b) take any pair with dᵢ − dⱼ = n. Then tᵢ − tⱼ = (dᵢ − dⱼ) − (j − i) > 0. For two pancakes u, v write F(u, v) = ⌊(t_u − t_v)/n⌋ − ⌊(u − v)/n⌋, so that the pair contributes |F(u, v)|.

For a third pancake l, choose its copy with j − n < l < j. The change lowers F(i, l) by 1 and raises F(j, l) by 1. So l contributes a change of −2 if F(i, l) ≥ 1 and F(j, l) ≤ −1, a change of +2 if F(i, l) ≤ 0 and F(j, l) ≥ 0, and 0 otherwise.

*Case 1: tᵢ − tⱼ < n.*
- If i < l < j, then F(i, l) ≥ 1 means t_l < tᵢ, and F(j, l) ≤ −1 means t_l > tⱼ.
- If j − n < l < i, then F(i, l) ≤ 0 means t_l > tᵢ − n, and F(j, l) ≥ 0 means t_l < tⱼ.

In each range the other combinations give 0.

*Claim: if i < l < j, then tᵢ − n < t_l < tⱼ + n.* If t_l > tⱼ + n, then d_l − dⱼ = t_l − tⱼ + (j − l) > n, and the pair (l, j) has a smaller distance j − l. If t_l < tᵢ − n, then dᵢ − d_l = tᵢ − t_l + (l − i) > n, and the pair (i, l) has a smaller distance l − i. In (a) both contradict the choice of the pair, and in (b) no difference exceeds n.

Call l *inner by position* if it has a copy between i and j, and *inner by target* if some copy of its target lies between tⱼ and tᵢ. By the claim, an l that is inner by position and by target has t_l itself between tⱼ and tᵢ, because the other copies of that interval lie outside (tᵢ − n, tⱼ + n). So every such l gives −2. Every l that gives +2 is inner in neither way, since then tᵢ − n < t_l < tⱼ.

Let P = j − i − 1 and Q = tᵢ − tⱼ − 1 be the numbers of l that are inner by position and by target. There are n − 2 choices of l, so #(both) − #(neither) = P + Q − (n − 2), and P + Q + 2 = dᵢ − dⱼ. The third pancakes therefore change ℓ by at most −2(dᵢ − dⱼ − n). The pair i, j itself has F(i, j) = 1 before and −1 after, so it contributes no change. In (a) the total is negative. In (b) it is at most 0. The replacement in (b) gives a lift of the same kind with the roles of i and j exchanged, so undoing it also changes ℓ by at most 0, and the change is exactly 0.

*Case 2: tᵢ − tⱼ ≥ n.* It is then > n, because the targets differ mod n, and dᵢ − dⱼ > n. A change of +2 would need t_l > tᵢ − n and t_l < tⱼ (when l < i), or t_l > tᵢ and t_l < tⱼ (when l > i). Both contradict tᵢ − tⱼ > n. The pair i, j has F(i, j) ≥ 2 before and F(i, j) − 2 ≥ 0 after, a change of −2. The total is negative. ∎

By (a), a minimum is reached by a lift with all displacements within n of each other. Write dᵢ = rᵢ + n·kᵢ with 0 ≤ rᵢ < n. A spread of at most n forces the kᵢ to take at most two consecutive values, with the lower value on the pancakes with the largest rᵢ. The condition Σdᵢ = 0 then fixes the lift, up to exchanges between equal rᵢ, which do not change ℓ by Lemma 2(b). That is one lift for each of the 2n targets, and M(p) takes O(n³) steps. ∎

## 4. Upper bound

Fix the optimal lift t from section 3, with ℓ(t) = M(p).

**Diagrams.** Let two neighbouring runs of pancakes L (size k) and R (size m) each be increasing in t. Merging them swaps exactly the pairs (x, y) with x in L, y in R, x > y. Number L from its right end and R from its left end. The cells (a, b), for the a-th of L and the b-th of R, that must be swapped form a Young diagram. Cell (a, b) is a swap at gap g₀ + b − a, where g₀ + 0 is the gap between L and R. It can be done as soon as (a − 1, b) and (a, b − 1) are done.

**Lemma 3 (rectangle).** A full a₀ × b₀ rectangle takes at most 2a₀b₀ − 1 + (a₀ + b₀ − 2) flips from its first swap to its last.

*Proof.* Do the cells level by level, a + b constant, alternating direction. On one level consecutive gaps differ by 2, so each move costs one flip by (T1). From the last cell of a level to the first of the next, the gap changes by ±1 and the direction turns, which costs two flips by (T2). There are a₀b₀ swaps, a₀b₀ − 1 moves between them, and a₀ + b₀ − 2 of these moves cost one extra flip. ∎

**Lemma 4 (merge).** A merge with run sizes k and m, after its first swap is reached, takes at most 2·(number of swaps) + 7(k + m)(log₂ k + 1) flips.

*Proof.* Take a diagram with r rows and q columns. Let a₀ = ⌈r/2⌉ and let b₀ be the length of row a₀. Do the a₀ × b₀ rectangle, then the part to its right (rows above a₀), then the part below it (rows after a₀), each in the same way. The order of swaps is allowed. Each remaining part has at most r/2 rows, so the depth is at most log₂ k + 1. The two parts together have fewer than r rows and at most q columns, so at each depth the sum of r + q is at most k + m.

All gaps of a diagram lie in a window of length r + q. By Lemma 3 a rectangle costs at most r + q more than two flips per swap. Entering each of the two parts costs at most 2(r + q) + 3 flips by (T3). One flip per move is already counted in the two flips per swap, so each entry adds at most 2(r + q) + 2. The two never start at the gap just used, since that would undo a swap, so (T3) applies. The extra cost of one diagram is at most r + q + 2(2(r + q) + 2) = 5(r + q) + 4 ≤ 7(r + q), since r + q ≥ 2. Sum over all diagrams. ∎

**The whole stack.**

1. Merge-sort positions 0, …, n − 1 by t, using only gaps 0, …, n − 2. Every swap exchanges a pair that is out of order. The merges at one depth have total size n. By Lemma 4 they cost O(n log n) extra flips, and moving from one merge to the next costs O(n) per depth. Over all depths this is O(n log² n) extra flips.
2. The window is now increasing in t. Pancakes x and y still have to cross when x > y + n, where y + n is the next copy of y across the cut. No further crossing is needed: for i < j, tⱼ − tᵢ = dⱼ − dᵢ + j − i ≤ 2n − 1 and tᵢ − tⱼ ≤ n − 1. So every pair has |⌊(tⱼ − tᵢ)/n⌋| ≤ 1, and steps 1 and 2 together use exactly ℓ(t) = M(p) swaps.
3. The targets in the window span at most 2n − 1. So no pancake is both an x and a y in step 2: x > y + n and y > z + n would give a span above 2n. The x form a run at the right end of the window, the y a run at the left end, and the two runs meet at gap n − 1. Step 2 is therefore a single merge of size at most n, with O(n log n) extra flips.
4. The circle is now in sorted cyclic order. Moving g to its final gap with the right sign costs O(n).

In total d(p) ≤ 2M(p) + O(n log² n), and every step is polynomial. ∎

## 5. Computed, not proved

`near_optimal.py` carries out sections 3 and 4. `check_near_optimal.py` compares it with breadth-first search. `swaps_vs_flips.cpp` gives exact data.

- For **every** stack with n = 5 to 8, the computed M(p) equals the breadth-first value, the constructed flips do sort the stack, and 2M − 1 ≤ d ≤ constructed length.
- Exact values of d − 2M:

| n | largest d | largest M | range of d − 2M | stacks where every shortest sequence uses more than M swaps |
|---|---|---|---|---|
| 5 | 8 | 3 | −1 … 6 | 0 of 120 |
| 6 | 12 | 4 | −1 … 8 | 117 of 720 |
| 7 | 15 | 6 | −1 … 9 | 1,040 of 5,040 |
| 8 | 21 | 8 | −1 … 11 | 7,794 of 40,320 |
| 9 | 27 | 11 | −1 … 15 | 41,753 of 362,880 |
| 10 | 35 | 14 | −1 … 16 | 789,584 of 3,628,800 |

  The largest d agree with Table 2 of Sawada and Williams.
- The largest d − 2M grows slowly here. This suggests that the true error term is O(n), which is not proved.
- One random stack at each size:

| n | lower bound 2M − 1 | constructed | ratio |
|---|---|---|---|
| 100 | 3,175 | 5,317 | 1.67 |
| 200 | 12,145 | 18,104 | 1.49 |
| 400 | 51,029 | 67,690 | 1.33 |
| 800 | 208,677 | 251,991 | 1.21 |

## 6. Why this does not settle the conjecture, and what failed

The exact minimum also counts travel and turns, and these interact with the swaps.

- **Minimum swaps are not enough.** From n = 6 on, some stacks need more than M swaps in every shortest sequence (last column above). Passing two pancakes while swapping them costs 2 flips. Passing them without a swap costs 4. So it can pay to swap a pair and swap it back later. For n = 7, the stack 1 2 3 5 4 6 7 has M = 1, but every shortest sequence uses at least 3 swaps.
- **A counting formula for sweeps fails.** In one sweep to the right each pancake moves left at most once, and in a sweep to the left each moves right at most once. This gives a necessary condition for sorting a line with given numbers of sweeps, and it can be tested by network flow. It is not sufficient: 3 4 1 2 meets the condition for one sweep each way, but two sweeps starting to the right do not sort it.
- **The cost is not convex in the lift.** The swap count is a sum of convex functions of the differences between the numbers of turns each pancake makes round the circle. If the true cost were convex in the same discrete sense, the best lift could be found by local steps. It is not: the midpoint inequality already fails for n = 4 and 5, and there are local minima that are not global (`convexity_test.py`). For n = 4, one full turn of the circle costs 8 flips and two full turns also cost 8. This rules out that shortcut, not every polynomial method. Computing the cost of a single fixed lift exactly is open too.
- **No hardness proof either.** We found no reduction that would show the exact problem to be NP-hard.

## 7. Running the checks

    python3 check_near_optimal.py 7      # all stacks, n = 5 to 7
    python3 near_optimal.py 200          # one random stack
    g++ -O2 -o swaps_vs_flips swaps_vs_flips.cpp && ./swaps_vs_flips 9
