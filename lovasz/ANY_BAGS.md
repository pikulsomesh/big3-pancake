# Joining points in any way, and a reflection near b

Three involutions a, b, c generate a finite group G, and (ab)³ = 1. X is the Cayley graph, D = ⟨b, c⟩, K = D ∩ aDa. *Points* are the cosets gD. Each coset of ⟨a, b⟩ is a *hexagon* and meets three points, so the hexagons form a system of triples of points. This page has a theorem on such triples and one use of it.

Everything here is proved in Lean in [lean/AnyBags](lean/AnyBags), with nothing assumed. A second Claude checked commit 1d0117e and found no gap; it read the cases for the payments to a block only roughly and relied on Lean there, and its own random test of Theorem 1 used d ≤ 32 (a tree in 208 of 208 cases) and was not conclusive for d = 78 and 80. No independent expert has reviewed it, and we did not search the literature for it.

## 1. The tree theorem

Let a finite set P of points and a finite family of triples of points be given, with numbers d, l, m, l ≥ 1 and ld = 2m, such that
1. every point is on m triples, and two points are on 0 or l common triples, so that every point has d neighbours;
2. if X and Z are not empty and no triple meets both, then at least d points are outside X ∪ Z;
3. if A and its complement have at least three points each, then at least 2m triples meet both.

Join the points into *bags* in any way. A *tree* is a set of triples, each with three points in different bags, that connects all bags and has no cycle; with V bags it has (V − 1)/2 triples, so V must be odd.

> **Theorem 1.** Let d ≥ 100, let the number of bags be odd, and let it be smaller than the number of points by E, where 5E ≤ d + 10. Then there is a tree.

There is no condition on the form of the bags, and none on the number of common neighbours of two points. What the proof uses of d and E is: some z ≥ 2 has 6z ≤ d, 3d ≤ z(z + 5) and 4E + z ≤ d + 4. So for large d the condition is E ≤ d/4 − O(√d).

**Proof.** If there is no tree, the theorem of Lovász on graphic matroid parity (in Lean in [lean/Graphic](lean/Graphic)) gives a partition of the bags into *parts*, and sets of parts, the *blocks*. Two blocks have at most one common part. If the points of a triple are in three different parts, these three are in one block. If q is the number of parts and a block of k parts has weight w(k) = 2⌊(k − 1)/2⌋, then

  V + 3 + Σ w ≤ 2q, with V = |P| − E. (∗)

We look at the partition of the points that this gives, and keep only the blocks with at least three parts. Let M = |P| − q ≥ E. A part is *single* if it has one point; the other points are *joined* points. There are at most 2M of them.

*Few joined points: 2M + 4 ≤ d.* By (∗) and q ≤ V, it is enough to show Σ w ≥ q − 2.
- If a triple has a single point x and a point y of another part, and its points are not in three parts, then its third point is in the part of y. So x and y are then not both single.
- (i) Every joined part is in a triple with three parts, one of them single, and the single one is outside any three given single parts. Otherwise each point of the part has at least d + 1 − 2M + (k − 2) − 3 ≥ k neighbours among the other single points, where k is the size of the part, and the triples with them have two points in the part. But a point has only k − 1 partners in its part.
- (ii) Every part is in a block: for joined parts by (i), and a single point in no block would have all its d neighbours among the joined points.
- (iii) Call a part of a block *shared* if it is in another block too. Let B be a block that does not contain all single parts, and let it have at most three shared parts. Then all single parts of B are shared. Otherwise no triple meets both a single part of B that is not shared and a single part outside B, and at most 2M + 3 < d points are left, against 2. Then by (i) the joined parts of B are shared too. So B has exactly three parts, all shared.
- (iv) At most one block contains all single parts. So with s(B) shared parts, 2|B| ≤ 2w(B) + s(B) for all blocks but one, and the exception costs at most 4. Sum over the blocks: a part in t ≥ 1 blocks is counted 2t times on the left, and at most t times in Σ s if t ≥ 2, and not at all if t = 1. So 2Σ|B| − Σ s ≥ 2q, and Σ w ≥ q − 2.

*Many joined points: 2M + 3 ≥ d.* Call a part *small* if it has 2 to z points and *large* if it has more. For a part Y of a block B let t be the number of triples at Y with three parts in B. The part Y pays to B
- 1 − t/m if it is single,
- 1/2 + (z + 1)/(2d) if it is small,
- 1 + t/(2m) if it is large.

*Every block B of k parts is paid at least k − w(k)*, which is 1 for odd k and 2 for even k. This is clear with four small or two large parts. Else let X be the set of single points of B, S the set of points in small parts and U the other points; U is not empty, because few parts of B are joined but M is large. Let σ be the sum of 1 − t/m over X, and τ the sum of t/m over the large parts. A triple that meets X and U is counted in σ or has a large part. If B has no small part and |X| ≥ 3, condition 3 gives σ + τ ≥ 2. If |X| ≥ 2 and |U| ≥ 2, the triples from X to U, counted at their points in X, number at least l(d − |S| − 1): each point of X has at least d + 1 − |X| − |S| neighbours in U, and each point of U at least d + 1 − |U| − |S| in X, and a triple at x covers at most two pairs; if neither count is enough, both X and U are large, and by condition 2 at least d − |S| points of X have a neighbour in U, each on l triples. So σ + 2τ + 2(|S| + 1)/d ≥ 2. For one single point, 2σ + 4τ + 2|S|/d ≥ 2. Here |S| ≤ z times the number of small parts, and 6z ≤ d. The few cases for the numbers of small and large parts follow.

*Every part keeps enough.* Give a part Y with k points the amount k − 2, plus 1 for each of its blocks, plus (x₁ − x₂)/m, minus its payments. Here x₁ and x₂ are the numbers of triples with exactly one and exactly two points in Y whose points are in exactly two parts. Then Y keeps at least ½(1 − (z + 5)/d)(k − 1).
- k = 1: x₂ = 0 and the amounts cancel to 0.
- Small Y: 2x₂ ≤ lk(k − 1), so x₂/m ≤ k(k − 1)/d. If Y is in a block, it gains at least ½(1 − (z + 1)/d). If it is in no block, x₁ ≥ mk − lk(k − 1).
- Large Y: 2x₂ + x₁ + Σ t ≤ mk, which gives k/2 − 2 and more, and 3d ≤ z(z + 5) is used.

Each triple with exactly two parts is counted once in x₁ and once in x₂. So the sum over all parts is |P| − 2q + Σ w + (something not positive), and by (∗) this is at most E − 3. Hence ½(1 − (z + 5)/d)M + 3 ≤ E. With 2M ≥ d − 3 this contradicts 4E + z ≤ d + 4. ∎

*The hexagons.* If X is bipartite and |bc| ≥ 3, the hexagons satisfy conditions 1 to 3 with m = |bc|, d the number of neighbours of a point, if d ≥ 6. For K = 1 we have l = 1 and d = 2m, and if K = {1, r} with a reflection r we have l = 2 and d = m.

## 2. A reflection near b

> **Theorem 2.** Let K = {1, r}, where r = (cb)ᵏb is a reflection of D with (rb)² ≠ 1, and let m = |bc| ≥ 100 and 10|k| ≤ m + 5. Then X has a Hamilton cycle. The number m may be even or odd.

**Proof.** If X is not bipartite, or the number of points is odd, or a ∈ D, this is known. Otherwise take the closed curve through the points D and aD of section 10 of [LARGE_DEGREE.md](LARGE_DEGREE.md), in the direction with the smaller turn N = min(n, m − n) for r = (cb)ⁿb, 0 < n < m. It gives a 2-factor with an odd number of cycles. Each cycle has its own points, and these sets are the bags: the points on the curve are one bag with at most 4 points, and the curve has N − 1 bands for each of its two hexagons, each joining two points. So E ≤ 2(N − 1) + 3 = 2N + 1. Since N ≤ |k|, we have 5E ≤ m + 10, and Theorem 1 gives a tree of hexagons with points on three different cycles. These hexagons are not touched by the curve, and switching them joins all cycles to one. ∎

Theorem 15, part 3, of LARGE_DEGREE.md has the condition 100 min(n, m′ − n) ≤ m′, and allows any K₀. Theorem 2 is for K = {1, r} only.

*Computed.* Before the proof we tested Theorem 1 on the hexagons of about 45 groups with l = 2, with random and with adversarial bags. There was a tree whenever E ≤ m/2. With m/2 + 1 there are counterexamples, in groups with 3m/2 points. So the constant 1/5 is not the best one, but it cannot be larger than about 1/2.

## 3. Lean

| | |
|---|---|
| Theorem 1 | `AnyBags.exists_tree`, with z: `AnyBags.exists_tree_z` |
| conditions 1 to 3 | `AnyBags.Tri`; for hexagons `AnyBags.tri_hx` |
| few, many joined points | `AnyBags.Tri.few`, `AnyBags.Tri.many` |
| bags of the curve | `AnyBags.card_bags` |
| Theorem 2 | `AnyBags.hamilton_cycle_of_near` |
