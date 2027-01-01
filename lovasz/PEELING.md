# Reducing the Lovász conjecture one subgroup at a time

**Status.** Theorems 1 to 4 are proved below and in Lean, with nothing assumed ([`lean/Peeling`](lean/Peeling)). A second AI session re-derived sections 1 and 2, compared them with the Lean statements, ran its own tests and found no gap. No independent expert has reviewed them. The Lovász conjecture remains open. These are reductions: they turn a Cayley graph without a Hamilton path or cycle into a *smaller* symmetric graph without one, when a suitable subgroup exists. Section 5 says what they do not cover.

G is a finite group, S a generating set with S = S⁻¹, and Cay(G, S) joins g to gs. For a subgroup H, *the part on H* is the subgraph on H; its edges are the s ∈ S ∩ H. The *coset graph* Γ has the cosets gH as vertices, and joins two cosets if an edge of Cay(G, S) does. G acts transitively on it. The *overlap* of s is H ∩ sHs⁻¹.

A graph is *Hamilton-connected* if every two vertices are the ends of a Hamilton path. A bipartite graph is *laceable* if this holds for every two vertices of different colours. The [Dupuis–Wagon conjecture](https://arxiv.org/abs/2612.40234) says that every vertex-transitive graph with a Hamilton cycle has one of these properties, except long cycles and the dodecahedron. In particular it expects this of every connected Cayley graph of degree at least 3 that has a Hamilton cycle.

## 1. Results

**Theorem 1 (reduction).** Let the part on H be Hamilton-connected, and let the overlap of every s ∈ S outside H have at least 3 elements.

- If H ≠ 1 and Γ has a Hamilton path, so has Cay(G, S).
- If Γ has at least 3 vertices and a Hamilton cycle, so has Cay(G, S).

So under these conditions a Cayley graph without a Hamilton path gives a smaller connected vertex-transitive graph Γ without one: a smaller counterexample to the full conjecture of Lovász.

**Theorem 2 (one involution outside H).** Let s² = 1, and let s be the only element of S outside H. If the part on H is Hamilton-connected, Γ has at least 3 vertices, and Γ has a Hamilton cycle, then so has Cay(G, S). No condition on the overlap is needed. Here Γ is arc-transitive.

**Theorem 3 (complete coset graph).** Let H < K ≤ G, and suppose that every element of K outside H lies in HsH for some s ∈ S. If the part on H is Hamilton-connected and every overlap (for s ∈ S ∩ K outside H) has at least 3 elements, then the part on K is Hamilton-connected.

The hypothesis on double cosets holds, for example, if K acts 2-transitively on the cosets of H and S ∩ K is not inside H (`double_of_two_transitive` in Lean, for K = G). Theorem 3 can be repeated along a chain of subgroups.

**Bipartite versions.** Let χ : G → {±1} be a homomorphism with χ(s) = −1 for all s ∈ S. The cycle part of Theorem 1, and Theorem 3, hold with "laceable" in place of "Hamilton-connected", if every overlap contains an element with χ = −1 (instead of 3 elements).

**Theorem 4 (symmetric and alternating groups).** Let 4 ≤ k ≤ n. Suppose that for each point j > k, S has an element that moves j and fixes all points after j.

- *Symmetric group.* If S also contains a set T of permutations of the first k points for which Cay(Sₖ, T) is Hamilton-connected, then Cay(Sₙ, S) is Hamilton-connected. S may contain anything else.
- *Odd permutations.* If all elements of S are odd and Cay(Sₖ, T) is laceable, then Cay(Sₙ, S) is laceable. Here k = 3 is allowed.
- *Alternating group.* If all elements of S are even and Cay(Aₖ, T) is Hamilton-connected, then Cay(Aₙ, S) is Hamilton-connected.

In all three cases there is a Hamilton cycle. Three starting sets are checked in Lean, so the following hold without further assumptions:

- odd S with (1 2), (2 3), (3 4),
- any S with (1 2), (2 3 4),
- even S with (1 2)(3 4), (1 2 3),

each together with one element for every later point as above. The elements for the later points are arbitrary otherwise.

*Computed, not in Lean.* For k = 4 every generating set works as a start: `check_peeling_s4.py` goes through all 27 cases in S₄ up to conjugation, and a similar run covered all generating sets of A₄ with at most three generators.

## 2. The joining argument

The vertices of a graph are divided into blocks. Call a pair (u, v) *allowed* if u ≠ v (Hamilton-connected case), or if u and v have different colours (laceable case). Suppose that in each block every allowed pair is joined by a path covering the block. Say that block q is *linked* to q′ if for every allowed (u, v) with u ∈ q there is an edge from some y ∈ q to some y′ ∈ q′ with (u, y) and (y′, v) allowed.

**Lemma A.** Let q₁, …, qₘ be different blocks, each linked to the next. Then every allowed pair u ∈ q₁, v ∈ qₘ is joined by a path covering these blocks.

*Proof.* For m = 1 this is the assumption. Otherwise take the edge y → y′ from q₁ to q₂ given by the link. Cover q₁ by a path from u to y, step to y′, and use induction for q₂, …, qₘ. ∎

**Lemma B.** Let s ∈ S, and let q, q′ be the cosets of g and gs. If the overlap of s has at least 3 elements, q is linked to q′ in the Hamilton-connected sense. If all of S has χ = −1 and the overlap has an element with χ = −1, they are linked in the laceable sense.

*Proof.* We may take g = 1. For m in the overlap, m ∈ H and ms ∈ sH, so m → ms is an edge from q to q′. In the first case we need m ≠ u and ms ≠ v, which excludes at most 2 values of m. In the second case we need χ(m) = −χ(u), and then χ(ms) = χ(u) = −χ(v) holds by itself. The overlap has elements of both signs. ∎

*Proof of Theorem 1.* Take the cosets in the order of the Hamilton path of Γ. By Lemma B each is linked to the next, and Lemma A gives the path. For a cycle, choose an edge from the last coset to the first one, say from g to gs. Lemma A gives a path from gs to g that covers everything, and this edge closes it. ∎

*Proof of Theorem 2.* Every vertex has exactly one edge that leaves its coset. We enter a coset at a vertex x, coming from the previous coset; then the edge of x leads back there. We leave at a vertex y whose edge leads to the next coset. The previous and the next coset are different, since the cycle has at least 3 cosets. So x ≠ y, and a path from x to y covers the coset. Γ is arc-transitive because every edge of Γ is the image of the pair (H, sH) under G. ∎

*Proof of Theorem 3.* Now any two cosets in K are joined by an edge of Γ, so they can be taken in any order.

- *u and v in different cosets.* Order the cosets with the one of u first and the one of v last, and use Lemma A.
- *u and v in the same coset q.* Take a path from u to v covering q. Look for neighbours x, y on it, and edges x → x′, y → y′ leaving q, such that x′ and y′ lie in different cosets. Lemma A joins x′ to y′ by a path through all other cosets, and we insert it between x and y. If no such neighbours exist, all edges leaving q go to one and the same coset. This is then the only other one, and we insert a path covering it from x′ to y′, where x′ = xs and y′ = ys. ∎

*Proof of Theorem 4.* Let H be the group of the first j points and K the group of the first j + 1 points, j ≥ k. K acts 2-transitively on its points, so all of K outside H is one double coset. Let s ∈ S ∩ K move the point j + 1. Its overlap consists of the elements of H that fix s(j + 1), so it is the full group on the other j − 1 points. It contains a transposition if j ≥ 3, and two transpositions and 1 if j ≥ 4. In alternating groups and j ≥ 4 it contains 1, a 3-cycle and its inverse. Apply Theorem 3 with H and K, step by step. ∎

## 3. What this says about a smallest counterexample

This section is a guide and not a theorem, because it relies on the Dupuis–Wagon conjecture for smaller groups.

Let Cay(G, S) be a connected Cayley graph without a Hamilton cycle, with |G| ≥ 3 as small as possible, and with S chosen so that no s can be left out together with s⁻¹. Suppose S has at least 3 elements up to inverses and does not consist of three involutions. Then we can choose s ∈ S so that the subgroup H generated by the rest has a part of degree at least 3: if the rest would be just two involutions, leave out one of these instead. By minimality the part on H has a Hamilton cycle. The Dupuis–Wagon conjecture then expects it to be Hamilton-connected or laceable. The laceable case is only partly covered, see section 5. Suppose it is Hamilton-connected.

If H has index 2, Theorem 3 gives a Hamilton cycle, since H is normal and the overlap is all of H. So the index is at least 3, and one of these holds:

1. Γ is a smaller vertex-transitive graph without a Hamilton cycle, and arc-transitive if s² = 1. Apart from graphs with at most 2 vertices, only four connected vertex-transitive graphs without a Hamilton cycle are known: the Petersen graph, the Coxeter graph, and the two obtained from them by replacing vertices by triangles.
2. s is not an involution, and its overlap has at most 2 elements. Then each coset has at least |H|/2 neighbours in Γ, so Γ is dense compared with H.

So what is left, besides these two and the bipartite cases below, are generating sets with two elements and sets of three involutions. This matches the experience that Cayley graphs of degree 3 and 4 are the hard ones.

**The converse is false.** For A₅ with H ≅ S₃, generated by an involution and a 3-cycle, there are 6 involutions s for which Γ is the Petersen graph. All 6 Cayley graphs have a Hamilton cycle. So a coset graph without a Hamilton cycle does not give a counterexample.

## 4. Test

`check_peeling.py` takes random generating sets with three elements up to inverses, none of which can be left out, and asks whether Theorem 1, 2 or the bipartite version applies for some choice of s. It also searches each Cayley graph for a Hamilton cycle directly.

| group | sets | a theorem applies | Hamilton cycle found |
|---|---|---|---|
| A₅ | 300 | 214 | 300 |
| S₅ | 300 | 281 | 300 |
| PSL(2,7) | 150 | 143 | 150 |

In the remaining sets, the parts on H were cycles (generated by two involutions), or were bipartite in a graph that is not, except for one set in S₅ with a small overlap where one subgroup was too large to test.

The second AI session tested on its own that every generating set of S₄ and A₄ works as a start. In random subgroups of S₅ to S₇ it built the cycles and paths of the proofs step by step, 384 for Theorem 1, 267 for Theorem 2 and 2,920 for Theorem 3, and all were correct.

## 5. Open, and dead ends

- **Two generators, and three involutions.** Then every H is cyclic or dihedral, and the part on H is a cycle or an edge. In a long cycle only neighbours are joined by a Hamilton path, so nothing above applies. Every finite simple group has two generators, so this core cannot be avoided by choosing the group.
- **Bipartite part on H, but Cay(G, S) not bipartite.** Entering and leaving a coset must respect its colours, and the colours of different cosets do not fit together. The sign of the closed route then matters, and we have no argument that a Hamilton cycle of Γ with the right sign exists. For symmetric groups this happens when the first even element comes at a point j ≥ 5. Theorem 4 does not cover these sets.
- **Reduction to simple groups through normal subgroups.** The [solvable case](NORMAL_CAYLEY.md) rests on a lemma for p-groups acting on layered digraphs. It fails for other groups: the Cayley digraph of ℤ₆ for {2, 3} is strongly connected and has no directed Hamilton cycle. So a Hamilton cycle of G/N does not lift through a general normal subgroup N by this method. We found no reduction of the conjecture to simple groups in the literature either.
- **Embedding a bad group into a simple one.** If H < G and the part on H has no Hamilton cycle, Cay(G, S) may still have one, since a Hamilton cycle of G may visit H many times. So counterexamples do not pass to larger groups.

## 6. Prior work

A search on 26 December 2026 found the following. We did not find Theorems 1 to 4, but the arguments are short, so they may be known. Do not call them new.

- Lemma 7 of [Generating all invertible matrices by row operations](https://arxiv.org/html/2405.01863v2) is the joining argument for Hamilton-connected blocks when every two blocks are joined by three disjoint edges. Theorem 3 is an application of it to cosets, plus the laceable version.
- [On the Dupuis–Wagon conjecture](https://arxiv.org/abs/2612.40234) (December 2026) joins paths through blocks in the same spirit. It proves that for each α > 0 every large enough connected vertex-transitive graph of degree at least αn is Hamilton-connected or laceable.
- For symmetric groups generated by transpositions, laceability is well known. Searches also show work on generators of Coxeter groups. We read those only as search results.
