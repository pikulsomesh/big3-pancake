# Beyond order 3: when ⟨a, b⟩ and ⟨b, c⟩ share a four-group

**Status.** By an AI session on 26 December 2026. Both theorems in section 1 are proved in Lean with no published result assumed ([`lean/Klein`](lean/Klein), [`lean/OddTree`](lean/OddTree)). Section 4 is computed only. A second AI session checked the first version of this page, with Theorem 2, re-derived section 3 and found no gap. Another one checked the proofs in ODD_TREES.md, also with no gap. No independent expert has reviewed this. It does not settle the Lovász conjecture.

## 1. Result

G is a finite group and a, b, c are involutions in G. A **line** is a left coset of D = ⟨b, c⟩, that is, one bc-cycle of the Cayley graph X = Cay(G; a, b, c). Two lines are joined in the **line graph** Γ when an a-edge joins them.

**Theorem 1.** Let a, b, c generate G, let |bc| = 2r and aba = (bc)^r. Then X has a Hamilton cycle.

There is no further assumption. The proof is in [ODD_TREES.md](ODD_TREES.md), section 4. It uses the method below and the theorem on odd spanning trees proved there.

**Theorem 2** (the first version, which needs a Hamilton path instead of the tree theorem). Let |bc| = 2r, aba = (bc)^r and a ∉ D. Suppose Γ has a Hamilton path, and either the number of lines is not 2 mod 3, or every line has at least three neighbours in Γ. Then X has a Hamilton cycle.

Here |ab| = 4, because aba commutes with b, and |bc| can be any even number. No relation of order 3 is needed.

**Why it works.** Γ is connected and vertex-transitive and has only |G|/4r vertices. A Hamilton cycle of X comes from a suitable spanning tree of Γ, and such a tree always exists.

**Prior work.** Not found in a short search. [Aboomahigir and Nedela 2019](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/view/1034) treat girth at most 6; we saw only the abstract this time. That is not enough to call the result new.

## 2. Why this replaces the hexagon switch

Switching a hexagon joins three cycles or changes nothing useful, so one has to find a *forest* of hexagons, and Lovász's matroid parity theorem does that. For an octagon, (ab)⁴ = 1, a switch involves four strands and no such theorem is available.

Put z = (bc)^r. The relation says that the octagon ⟨a, b⟩ contains z, so it meets only **two** lines, each in two opposite places. An octagon is then an *edge* of Γ. The two strands on a line run in opposite directions around the octagon, so one switch does not join the two lines: it gives two cycles again. But the switches interact in a way that depends only on which octagons share a line, not on the order along the line. That turns the count of cycles into linear algebra over GF(2).

## 3. Proof

Let T be a spanning tree of Γ. Choose an octagon for each edge, and switch these octagons: replace their b-edges by their a-edges. The result, with all c-edges, is a 2-factor F of X.

**Claim.** If I + A(T) is nonsingular over GF(2), where A(T) is the adjacency matrix of T, then F is a Hamilton cycle.

*Proof.* Let f : G → GF(2) be constant on the cycles of F. We show that f is constant. Let h(y) = f(y) + f(yz). As z commutes with b and c, h does not change along c-edges, nor along b-edges outside switched octagons. Let J(y) = h(y) + h(yb) be the change along a b-edge. J is constant on each switched octagon, since a maps the coset y{1, b, z, bz} to itself up to order and f(ya) = f(y) there.

Go half a turn along a line, from y to yz. This meets each octagon at the line exactly once. As h(yz) = h(y), the values of J on the switched octagons at a line add up to 0. T is a tree, so removing leaves one by one gives J = 0. Hence h is constant on each line; call the value x_p on the line p.

Now follow f for the same half turn: x_p = f(y) + f(yz) is the sum of the changes f(u) + f(ub) at the switched octagons. Since f(u) = f(ua) and f(ub) = f(uba) = f(uaz), such a change equals h(ua) = x_q, where q is the other line of the octagon. So x_p = Σ x_q over the neighbours q of p in T, that is, (I + A(T))x = 0, and x = 0.

So f does not change along any b-edge. It is constant on lines, and it agrees on lines joined in T. So f is constant. ∎

**The tree.** Let v₀, …, v_{n−1} be a Hamilton path of Γ. For the path itself the equations x_k = x_{k−1} + x_{k+1} give the pattern t, t, 0, t, t, 0, …, and the last equation forces t = 0 unless n ≡ 2 (mod 3).

If n ≡ 2 (mod 3), every line has at least three neighbours, so n ≥ 5 and v₂ has a neighbour v_j with j ≠ 1, 3.

- *j ≥ 4.* Replace the edge v₃v₄ by v₂v_j. The equations at v₀ and v₁ give x₂ = 0, that at v₃ gives x₃ = 0, and that at v₂ gives x₁ = x_j. The remaining path v₄, …, v_{n−1} has n − 4 ≡ 1 (mod 3) vertices, so x vanishes on it. Then x_j = 0, so x₁ = x₀ = 0.
- *j = 0.* Replace the edge v₀v₁ by v₀v₂. Then x₀ = x₁ = x₂, the equation at v₂ becomes x₂ = x₃, and v₂, …, v_{n−1} is a path with n − 2 ≡ 0 (mod 3) vertices. So x = 0. ∎

## 4. Computed

`python3 check_klein.py seed seconds` takes random examples in S₅ to S₉. Two runs of 45 seconds, 95 cases in all (the same type can appear in both runs), group orders up to 5,040:

- **|ab| = 4.** 27 cases with a Hamilton path of Γ found, and a Hamilton cycle of X walked in all 27. Two of them needed the exchanged edge.
- **A formula for longer relations.** Let ⟨a, b⟩ ∩ ⟨b, c⟩ = {1, b, z, bz} with |ab| = 2k, |bc| = 2r, z = (bc)^r and **(ab)^k = bz**. Both k and r are free, so there may be no short relation at all. (For k = 2 this is the relation aba = z of the theorem.) Each 2k-gon meets k lines. Switch a set of 2k-gons that forms a forest, and let Q be the forest whose vertices are the lines and the switched 2k-gons. The number of cycles was always the number of components of Q plus the corank of I + Deg(Q) + A(Q) over GF(2). This held in all 95 cases, five random forests each. The argument of section 3 should prove it, but that is not written out or formalized. The condition (ab)^k = bz is needed. In the other case, (ab)^k = z, the formula fails: for |G| = 8, |ab| = 4 and bc = (ab)², switching the one octagon joins the two lines into 1 cycle, while the formula gives 2.
- **But the switches alone are not always enough** for |ab| ≥ 6. In 21 of 59 searched cases with |ab| ≥ 6 (one-off program, not kept), random search over all sets of 2k-gons did not reach one cycle. In small ones, such as |G| = 36 with |ab| = |bc| = 6 and three lines, the best was three cycles. These are limits of this kind of 2-factor. They do not show that X has no Hamilton cycle.

## 5. The tree theorem

Every connected graph with minimum degree at least 3 has a spanning tree T with det(I + A(T)) odd. This was a conjecture here and is now proved, also in Lean: see [ODD_TREES.md](ODD_TREES.md).

*Earlier evidence.* True for all graphs with at most 7 vertices (one-off program). `python3 check_odd_trees.py` tried about 380,000 random graphs with 4 to 24 vertices and never needed more than 22 random trees. Minimum degree 2 is not enough: the 5-cycle has no such tree. With at most 7 vertices it is the only exception of minimum degree 2. For weighted graphs the statement is false in general: K_{2,3} with weight 0 on its three vertices of degree 2 has no good tree.

## 6. Dead ends for (ab)ᵏ = 1, k ≥ 4, without the four-group

- **Small local repairs.** For 4-cycles one can always merge two cycles by a local change. We looked for a bounded cluster of octagons that does the same. If no other short relation is present, the octagons near a point form a tree-like pattern, and a change inside a finite cluster cannot alter which links are used. So each octagon keeps its two choices independently, and the bad pairings of a single octagon (29 of 105, see [GIRTH_OTHER.md](GIRTH_OTHER.md)) stay bad. Any argument has to be global. (This is reasoning, not a formal theorem.)
- **High connectivity alone.** An abstract system of octagons on cycles can have every cut large and still never give one cycle, for example when each octagon meets some cycle in two consecutive places. So the symmetry of the group has to be used, not only connectivity.
- **Orientable version.** If (ab)² = (bc)^r instead, this element is central in G, and the group is an extension of one with (ab)² = 1. Nothing essentially new appears.

## 7. Files

| file | content |
|---|---|
| `lean/Klein/Core.lean` | the claim in section 3 |
| `lean/Klein/PathTree.lean` | the trees |
| `lean/Klein/Main.lean` | Theorem 2, `Klein.hamilton` |
| `lean/Klein/SpanningTree.lean`, `lean/Klein/General.lean` | Theorem 1, `Klein.hamilton_all` |
| `lean/OddTree/` | the tree theorem of section 5 |
| `check_klein.py`, `check_odd_trees.py` | sections 4 and 5 |
