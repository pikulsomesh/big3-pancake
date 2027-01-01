# Cubic vertex-transitive graphs of girth 3, 4, 5, and longer even cycles

**Status.** Notes by an AI session on 26 December 2026, following [GIRTH6.md](GIRTH6.md). Sections 1 to 3 are short written arguments. A second AI session checked them, reproduced the table of pairings in section 4, and corrected an error in item 1 there. Section 4 records where the method of GIRTH6.md fails for longer cycles. Sections 2 and 3, the Corollary and part of item 1 of section 4 are proved in Lean, see [lean/GirthOther](lean/GirthOther/README.md); girth 4 needs no published classification there. No independent expert review.

## 1. Summary

The starting point is the classification of cubic girth-regular graphs of girth at most 5 by [Potočnik and Vidali](https://ar5iv.labs.arxiv.org/html/1802.01881), Theorem 1.3 (read through a page-reading tool). Apart from a few known graphs, every vertex lies on exactly one shortest cycle.

| girth | graphs | what we can say |
|---|---|---|
| 3 | K₄; truncations of cubic arc-transitive graphs Λ | hamiltonian if and only if Λ is, and the same for paths. **Open in general** |
| 4 | prisms, Möbius ladders; every vertex on one 4-cycle | **Hamilton cycle always** |
| 5 | Petersen graph, dodecahedron; every vertex on one 5-cycle | Hamilton path for the first two. **Open** for the rest |
| 6 | see [GIRTH6.md](GIRTH6.md) | Hamilton path always |

So there is no single theorem for every girth up to 6 yet. The clean statement is for the even ones:

**Corollary.** Every connected cubic vertex-transitive graph of girth 4 or 6 has a Hamilton path. (For girth 6 this rests on GIRTH6.md.)

## 2. Girth 4

Prisms and Möbius ladders are hamiltonian. Otherwise each vertex lies on exactly one 4-cycle. These squares and the remaining edges (links) are as in GIRTH6.md, section 3. In each square choose one of its two perfect matchings. With all links this gives disjoint cycles covering X. Take a choice with the fewest cycles. If there are at least two, then, as X is connected and links lie inside cycles, some square has its two chosen edges on different cycles. Changing the choice in that square joins the two cycles, a contradiction. So X has a Hamilton cycle. ∎

Symmetry is not used. This is the known fact that a connected 4-regular graph has an Eulerian circuit avoiding one given transition at each vertex, usually credited to Kotzig. For Cayley graphs of girth 4 the result is in [Aboomahigir and Nedela 2019](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/view/1034), Theorem 2.2.

## 3. Girth 3 and 5: why they stay open

**Girth 3.** Let X be the truncation of Λ: each vertex of Λ is replaced by a triangle. *X has a Hamilton path (cycle) if and only if Λ has one.*

*Proof.* A Hamilton path or cycle of Λ passes each vertex once, and can pick up all three vertices of the triangle there. Conversely let P be a Hamilton path of X. If P meets a triangle in more than one piece, one piece is a single vertex u. An inner vertex of P uses two of its three edges, so at least one edge of the triangle. So u is an end of P. Remove such ends, at most two. Now P meets each triangle in one piece, and contracting the triangles gives a Hamilton path of Λ. For a cycle no piece can be a single vertex. ∎

Λ runs over all connected cubic arc-transitive graphs, of any girth. (It may have parallel edges: the triangular prism is the truncation of the graph with two vertices and three edges.) So girth 3 contains the path question for all of these, and it is not an easier small case. The Petersen graph and the Coxeter graph give truncations without a Hamilton cycle.

**Girth 5.** If every vertex lies on one 5-cycle, for example in Cay(⟨x, c⟩; x, c) with x⁵ = c² = 1, a pentagon has no perfect matching. So a 2-factor cannot use all links. If it uses four links at each pentagon, the unused links form a perfect matching F of the 5-regular graph of pentagons, and F already determines the 2-factor: the vertex of the unused link takes both its pentagon edges, and one more edge joins the two opposite vertices. So the free choices are no longer local, one for each pentagon, but the choice of a perfect matching. The method of GIRTH6.md has nothing to act on. Aboomahigir and Nedela also list this Cayley case as undecided.

## 4. Where hexagons are needed

Let every vertex of X lie on exactly one 2k-cycle, and choose one of its two perfect matchings in each. Most of GIRTH6.md does not use k = 3: the set-up, the cycle space Λ as a Lagrangian subspace, the reduction, the quadratic form of Lemma 6 and its link with bipartite graphs, and the cut inequality as an idea. What needs k = 3 is this.

1. **The family L(t).** V₀ = **1**^⊥/**1** has dimension 2k − 2, and s_t(w) = t·a(w) + b(w), with w in a space of dimension k − 1. Put B(w, w′) = ⟨a(w), b(w′)⟩. In characteristic 2, L(t) is isotropic for all t exactly when B is *symmetric*. Such families exist for every k. But if the quadratic form Q of Lemma 6 is to vanish on L(t) as well, then, as Q(s_t(w)) = t·B(w, w), B has to be *alternating*. It is nondegenerate, because L(0) and L(∞) are complementary, so k − 1 must be even. For k = 4, 6, 8, … a family exists, but not one on which Q vanishes, and the proof of Lemma 6 breaks.
2. **Lemmas 1 and 2.** For k = 3, B is the determinant form on a 2-dimensional space, where B(w, w′) = 0 means that w and w′ are proportional. This gives Lemma 1, and Lemma 1 gives Lemma 2: a generic value of t can always be replaced by one of the two matchings. For k ≥ 4 the space has dimension at least 3, so B(w, w′) = 0 no longer means proportional, for any choice of B. Lemma 2 then has no proof.
3. **The conclusion fails locally.** Without symmetry the statement itself changes at k = 4. Take one 2k-gon whose ends are paired by links in any way. *Computed, all pairings:*

| 2k | pairings where both matchings give ≥ 2 cycles, X not bipartite | X bipartite | largest minimum |
|---|---|---|---|
| 4 | 0 of 3 in all | 0 | 1 |
| 6 | 0 of 15 in all | 3 | 2 |
| 8 | 17 of 105 in all | 12 | 2 |
| 10 | 245 of 945 in all | 80 | 3 |

   For k = 3 the only bad pairings are the three bipartite ones that Lemma 1 describes. For k = 4 there are bad pairings of both kinds.

**Parity.** Changing one 2k-gon in a bipartite X multiplies a permutation by a k-cycle. For odd k this is even, so the parity of the number of cycles is fixed as for hexagons. For even k it is odd, so parity is no obstruction to a Hamilton cycle.

**Computed for symmetric graphs.** Random Cay(⟨x, c⟩; x, c) with |x| = 2k and every vertex on exactly one shortest cycle, of length 2k; local search over the choices (repeats possible):

| 2k | graphs | result |
|---|---|---|
| 8 | 1,513, up to 2,592 vertices; 743 not bipartite, 770 bipartite | one cycle every time |
| 10 | 13, up to 1,440 vertices; 2 not bipartite, 11 bipartite | one cycle for the 2, two cycles for the 11 |

So the natural guess is that Theorem 2 holds for all k, with a Hamilton cycle always when k is even. This is a **conjecture** from few examples, above all for 2k = 10. If X may have other short cycles it fails: among Cayley graphs with x¹⁰ = c² = 1 and at most 18 decagons, exhaustive search found some that are not bipartite where the best choice gives two cycles (one-off program, not kept here).

**What a proof would need for k ≥ 4.** A replacement for Lemma 2. One option is to use only part of the choices, such as those that change a 2k-gon in three places at a time, which are like hexagon switches. We considered only families of the kind above.

    python3 check_long_cycles.py 1 60 4     # seed, seconds, k
    python3 check_long_cycles.py local      # table of pairings
