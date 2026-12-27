# Shortest loops with distinct points and both letters

**Status.** Working notes by an AI session, 26 December 2026. A computed conjecture and a reduction. Nothing here is proved except where another file is named. Proofs are in DEFECT.md, EXPANSION.md and EXISTENCE.md.

Setting: X bipartite, (ab)³ = 1, l = |ac|, m = |bc|, D = ⟨b, c⟩, points gD, triples = hexagons g⟨a, b⟩, d = degree of the point graph.

## 1. The loops

A *two-letter loop* is a word a s₁ a s₂ … a s_λ = 1 with all sᵢ ∈ {b, c}, both letters occurring, whose λ points are distinct. Toggling adds its a-edges and removes one edge sᵢ at each point, and leaves one cycle through these points. By the Lean theorem `HardCase.two_points` no parity condition on λ is needed: for λ even merge all points of the loop, for λ odd merge the b-points to one point and the c-points to another. X has a Hamilton cycle if the triples off the loop contain a forest that joins everything after this merging.

## 2. Tests

`two_letter_loops.cpp`: random groups, all shortest two-letter loops through 1 (at most 40), and up to 2 to 4 more steps if none is good. "Good" (full rank mod 2³¹ − 1 with random coefficients) is a certificate.

> **Conjecture (computed).** Let l, m ≥ 5 and D ∩ aDa = 1 (that is d = 2m). Then every shortest two-letter loop is good.

- With l, m ≥ 5: four runs, repeats between runs possible, orders up to 9,000, v ≤ 700. Overlap 1: 374 cases with a loop, and every shortest loop tested in them (at most 40 each) is good.
- |bc| = 5 alone: 34 cases, 144 loops, all good.
- **No such loop** was found up to length 40 (or before the step limit) in 2 cases with overlap 1: (|G|, m, l) = (2880, 15, 6) and (1296, 12, 6). It was missing much more often with overlap > 2. These groups need other loops.
- With l = 4 there are bad shortest loops, for example (|G|, m, l) = (5184, 4, 4). That case is settled by ORDER4.md.
- With overlap ≥ 2 there are bad loops also for l, m ≥ 5: in 34 case lines (with repeats) no loop of length up to L₀ + 2 was good, for example (|G|, m, l, d) = (3456, 12, 12, 8), (1200, 20, 20, 8) and (1680, 15, 20, 6). The smallest have v ≤ 12.

**Larger test by a second worker** (`tl.cpp`): 1,094 distinct cases with overlap 1 and l, m ≥ 5, orders up to 68,880. 1,091 have such a loop, and all 1,239 shortest loop classes are good. In the groups without a loop, exchanging a and b gives a good one. See `EXISTENCE.md` for when no loop exists. The program here keeps only one group for each (|G|, m, l), so it skips some groups. The case (1296, 12, 6) without a loop was not found again by the second worker.

**Long loops can fail:** (|G|, m, l) = (1944, 9, 6), letters ccb nine times.

**Sufficient conditions:** `EXPANSION.md`.

**Small groups.** Overlap 1 gives every point 2m different neighbours, so v ≥ 2m + 1 and |G| ≥ 2m(2m + 1) ≥ 110. So groups like one of order 96, where another session found that a shortest loop fails, do not meet the conditions.

**Settled pairs.** [ORDER6.md](../order6/ORDER6.md) proves a Hamilton cycle for |ac| = 6 and seven more pairs of orders, with overlap 1. [ORDER5.md](../order5/ORDER5.md) does the same for |ac| = |bc| = 5. [ORDER57.md](../order57/ORDER57.md) does it for the orders 5 and 7. [ORDER77.md](../order77/ORDER77.md) and [LAST_PAIRS.md](../order77/last_pairs/LAST_PAIRS.md) do it for |ac| = |bc| = 7.

## 3. What a proof has to exclude

By DEFECT.md (3), for λ even. In the simplest case Y₀ = S and all other parts are single points, a failure means that the triples off S fall into at least two components with an odd number of points. In general points outside S may also be put into Y₀, and each must cost another nearly closed piece.

A nearly closed piece B has fewer than m triples that go neither inside B ∪ S nor to a single point of S. So a shortest two-letter loop would nearly separate Γ into two odd pieces.

## 4. Open points

1. Existence of a two-letter loop for all groups with l, m ≥ 5 and overlap 1; the two cases above.
2. Shortest ⇒ not separating.
3. Overlap ≥ 2.
