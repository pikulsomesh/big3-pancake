# Looking for a counterexample to the Lovász conjecture

**Status, 26 December 2026.** No counterexample found. This note says which reasons for having no Hamilton cycle are impossible in a vertex-transitive graph, why the way the known exceptions arise cannot be repeated with more than three neighbours per vertex, and what was searched. Sections 2 and 3 are proved, with Lean proofs in [`lean/Obstructions`](lean/Obstructions). Section 4 is computed. Section 5 is a heuristic. A second AI session re-derived sections 2 to 4 and found no gap; it did not rerun the searches or compile the Lean files. No independent expert has reviewed any of it.

All graphs are finite, simple and connected. d is the valency, n the number of vertices, and δ(S) the set of edges leaving the vertex set S.

## 1. What was known

Four vertex-transitive graphs with at least 3 vertices and no Hamilton cycle are known: the Petersen graph (10 vertices), the Coxeter graph (28), and the graphs obtained from them by replacing each vertex by a triangle (30 and 84). All four have a Hamilton path. None is a Cayley graph.

- Every cubic vertex-transitive graph with at most 1,280 vertices was checked by [Potočnik, Spiga and Verret](https://arxiv.org/abs/1201.5317): 111,360 graphs, no other exception.
- Every cubic edge-transitive graph with at most 10,000 vertices was checked for the [extended Foster census](https://arxiv.org/html/2502.02250v1): 4,858 graphs, only Petersen and Coxeter fail. (We read both papers through a tool that summarises pages.)
- Babai's opposing conjecture says that for some ε > 0 infinitely many vertex-transitive graphs have no cycle longer than (1 − ε)n. No example is known.

## 2. Cuts cannot be the reason

**Theorem 1.** Let G be vertex-transitive of valency d ≥ 2.
(a) Every edge cut has at least d edges. (Mader; Watkins)
(b) Weight 2/d on every edge is a fractional Hamilton cycle: total weight 2 at each vertex and at least 2 on each edge cut.
(c) Deleting s ≥ 1 vertices leaves at most s components. (Known; attributed to Babai)

*Proof.* (a) Suppose the smallest cut has λ < d edges. Among all vertex sets with λ edges leaving, take a smallest, A. Then |A| ≤ n/2. If gA meets A for an automorphism g and gA ≠ A, then |δ(A ∩ gA)| + |δ(A ∪ gA)| ≤ 2λ, so A ∩ gA is a smaller set of the same kind, a contradiction. So the automorphisms that map some vertex of A into A preserve A, and they act transitively on A. Hence each vertex of A has the same number t of neighbours outside A, and t ≥ 1 because G is connected. So λ = t|A| and d ≤ t + |A| − 1 ≤ t|A| = λ, a contradiction. (b) follows. (c) Each component sends at least d edges to the deleted set, which can receive at most sd. ∎

So every obstruction that can be expressed by cuts alone, toughness included, is ruled out by symmetry.

The next family of conditions is that of **comb inequalities** (Chvátal; Grötschel and Padberg), the standard strengthening of the cut conditions in the travelling salesman problem. A comb is a vertex set H, the handle, and an odd number k ≥ 3 of disjoint sets T₁, …, T_k, the teeth, each with a vertex in H and a vertex outside H. If x is the 0/1 vector of a Hamilton cycle, then x(δ(H)) + Σ x(δ(Tᵢ)) ≥ 3k + 1.

**Theorem 2.** Let G be cubic and vertex-transitive, or just cubic and 3-edge-connected. Then weight 2/3 on every edge satisfies every comb inequality.

*Proof.* For a tooth T let t = |δ(T)| and let c be the number of edges between T ∩ H and T \ H. Both parts have at least 3 edges leaving, so t + 2c ≥ 6, and t ≥ 3. In whole numbers this gives t + c ≥ 5. The c edges of different teeth are distinct and lie in δ(H). So |δ(H)| + Σ|δ(Tᵢ)| ≥ 5k, and (2/3)·5k ≥ 3k + 1 as k ≥ 3. ∎

**Theorem 3.** Let G be vertex-transitive of valency d ≥ 4, and let every cut with at least two vertices on each side have at least d + 1 and at least (8d − 12)/5 edges. Then weight 2/d on every edge satisfies every comb inequality.

*Proof.* With t and c as before, it is enough that t + c ≥ 5d/3 for each tooth, since (2/d)(5d/3)k = 10k/3 ≥ 3k + 1. Write τ for the lower bound on nontrivial cuts, so t ≥ τ. Let a and b be the numbers of edges leaving T ∩ H and T \ H. Then t + 2c = a + b, so 2(t + c) = a + b + t. If both parts have at least two vertices, 2(t + c) ≥ 3τ. If one does, 2(t + c) ≥ d + 2τ. If neither does, c ≤ 1 and t + c ≥ 2d − 1. So it is enough that τ ≥ 7d/6 (which gives 3τ ≥ 10d/3 and d + 2τ ≥ 10d/3) and 2d − 1 ≥ 5d/3. The first holds because τ ≥ (8d − 12)/5 for d ≥ 6 and τ ≥ d + 1 for d = 4, 5. ∎

**Lemma.** Let G be vertex-transitive of valency d ≥ 3 with a cut of exactly d edges and at least two vertices on each side. Then the vertices divide into cliques of d vertices, and each vertex has exactly one neighbour outside its clique. (Known, Tindell; the proof here is a second session's.)

*Proof.* Take a smallest such set A with |A| ≥ 2 and d edges leaving, so |A| ≤ n/2. Suppose gA ≠ A meets A. By Theorem 1 and the usual uncrossing, A ∩ gA, A \ gA and gA \ A each have exactly d edges leaving. They are smaller than A, so they are single vertices, |A| = 2, and 2d − 2 ≤ d edges leave A, which is false for d ≥ 3. So the images of A divide the vertices, and as in Theorem 1 each vertex of A has the same number t of neighbours outside A. From t|A| = d, |A| ≥ 2 and d ≤ t + |A| − 1 we get t = 1 and |A| = d. ∎

**Corollary 4 (uses one published theorem).** Every vertex-transitive graph of valency at least 3 has a Hamilton cycle or satisfies every cut and every comb inequality with equal weights on all edges.

*Proof.* Theorem 2 covers d = 3. For d ≥ 4, van den Heuvel and Jackson ([J. Combin. Theory Ser. B 77, 1999](https://www.sciencedirect.com/science/article/pii/S0095895699919172)) proved that G has a Hamilton cycle if fewer than (8d − 12)/5 edges separate it into two components with at least two vertices each. (In a cut that small both sides are connected, because a side in two pieces has at least 2d edges leaving.) If there is a cut with exactly d edges and at least two vertices on each side, then for d ≥ 5 it is of this kind, and for d = 4 the Lemma and Theorem 5(a) give a Hamilton cycle. Otherwise Theorem 3 applies. ∎

We read only the abstract of van den Heuvel and Jackson. The other results in this note do not depend on it.

The Petersen and Coxeter graphs satisfy Theorem 2 and still have no Hamilton cycle. So **their failure is invisible to cuts and combs**, and the same is true of any further counterexample. Any proof of the conjecture through these inequalities must fail, and any new counterexample needs a finer reason.

**No small weak spots either.** In a cubic vertex-transitive graph of girth g, any cut with a cycle on each side has at least g edges ([Nedela and Škoviera 1995](https://dml.cz/handle/10338.dmlcz/132921), Theorem 17). Families of non-Hamiltonian cubic graphs are usually built by inserting many copies of a fragment of the Petersen graph through few edges. Here the only pieces that can be cut off by fewer than g edges are trees.

## 3. The known way to make exceptions does not repeat

Two of the four exceptions come from the other two by replacing vertices by triangles. The triangle graph of a cubic graph X has a Hamilton cycle exactly when X has one, and it is vertex-transitive exactly when X is arc-transitive. One can do the same with valency d, putting a clique of d vertices in place of each vertex.

**Theorem 5.** Let the vertices of G be divided into cliques so that each vertex has exactly one neighbour outside its clique, and n ≥ 3.
(a) If all cliques have even size, G has a Hamilton cycle. No symmetry is needed.
(b) If G is vertex-transitive of valency d ≥ 4, G has a Hamilton cycle.

*Proof.* Contract the cliques to get a multigraph Q, whose edges are the edges of G between cliques.

*Gluing.* Suppose some set U of edges of Q is connected, meets every vertex of Q, and has even degree everywhere. Pair up the ends of U inside each clique. The pairs and the edges of U form cycles. Direct them, and leave every other vertex fixed. This is a permutation σ of the vertices that moves each vertex inside its clique or along an edge of U, and never runs back and forth along one edge. Suppose two cycles of σ (fixed points count as cycles) meet the same clique. Each has a step p → σ(p), r → σ(r) inside that clique. Exchanging the images of p and r joins the two cycles and keeps these properties. Repeat until each clique meets one cycle only. As U is connected, there is one cycle in all.

(a) All of Q can serve as U. (b) By Theorem 1 every cut of Q has at least d ≥ 4 edges, so Q contains two edge-disjoint spanning trees (Nash-Williams; Tutte). Remove from Q a subset J of the first tree chosen so that all remaining degrees are even. What remains contains the second tree, so it can serve as U. ∎

So **this construction gives exceptions for d = 3 only**, and there it gives one exactly when X is itself an exception. By the Foster census a new one would have more than 30,000 vertices.

*What is new.* For d ≥ 5 part (b) follows from the theorem of van den Heuvel and Jackson, because the cut around one clique has d edges. For d = 4 their bound is just missed, and (a) covers it. The use of two spanning trees is a standard trick. We claim only the short proof and the Lean version. We did not find Theorems 2 and 3 stated, after a short search. They are easy, so they may well be known.

## 4. Computer search

**Every vertex-transitive graph with at most 47 vertices.** Computed: each of them with n ≥ 3 has a Hamilton cycle, except the Petersen graph, the Coxeter graph and the triangle graph of the Petersen graph. All transitive groups of degree 3 to 47 except 32 were run, 501,000 groups in all, among them 121,279 of degree 36 and 315,842 of degree 40.

Method: let G be such a graph and A its automorphism group. The edges of G form a union of orbits of A on pairs, and G contains a minimal connected union of such orbits. So it is enough to find a Hamilton cycle in each minimal connected union, for each transitive group in GAP's library. Each cycle is checked edge by edge. Where a minimal union has no cycle, all graphs with one more orbit were tested too, and all have a cycle. This covers all valencies.

- The only unions without a cycle are isomorphic to the Petersen graph, the Coxeter graph and the triangle graph of the Petersen graph. For these, two complete searches by different methods (paths, and complements of perfect matchings) both give zero Hamilton cycles.
- Order 32 was not run, because the groups are not in the library we had. It is covered by theory: the Sylow 2-subgroup of a transitive group of degree 32 is transitive, and Theorem 3 of [QUOTIENT_LIFTS.md](QUOTIENT_LIFTS.md) with Witte's theorem on groups of prime-power order gives a Hamilton cycle.
- The search relies on GAP's list of transitive groups being complete, and on 64-bit hashes to skip repeated graphs.

Such lists have been checked before for small orders. We did not find a published statement for all orders up to 47.

**Large cubic graphs.** Computed: a Hamilton cycle in every graph tried, 1,123 in all. Each cycle was walked in full. No graph was left undecided.

| family | graphs | vertices |
|---|---|---|
| Arc-transitive graphs of PSL(2, p) with vertex group S₄, p = 17, 31, 47, 79, 97, 113, 127 | 7 | 102 to 42,672 (girth 9 to 21) |
| Cubic Cayley graphs, random generators, of PSL(2, q) and PGL(2, p), q ≤ 49, p ≤ 37 | 792 | up to 58,800 |
| The same for A₇, S₇, A₈, S₈, A₉, M₁₁, M₁₂, PSL(3, 3), PSL(3, 4), PSU(3, 3), PSp(4, 3), Sz(8) | 324 | up to 181,440 |

Some of the attempts used generators of orders 2 and 3; there the triangles were contracted first. The first family was chosen because Petersen and Coxeter are arc-transitive cubic graphs whose group preserves no division of the vertices into blocks, and this family contains the known examples of that kind with larger order. Four of its members lie beyond the 10,000 vertices of the Foster census. A separate program checked the seven cycles.

Two graphs were undecided at first (PSL(2, 19) with 3,420 vertices, A₉ with 181,440). With restarts and more time, both have a cycle.

## 5. Why the exceptions are small (heuristic, not a proof)

A random cubic graph on n vertices has on average about e·√(π/2n)·(4/3)^(n/2) Hamilton cycles. Exact counts for symmetric cubic graphs:

| graph | n | Hamilton cycles | random average |
|---|---|---|---|
| **Petersen** | 10 | **0** | 4.5 |
| Heawood | 14 | 24 | 6.8 |
| Möbius–Kantor | 16 | 6 | 8.5 |
| Pappus | 18 | 36 | 10.7 |
| dodecahedron | 20 | 30 | 13.5 |
| Desargues | 20 | 24 | 13.5 |
| Nauru | 24 | 18 | 22.0 |
| F26A | 26 | 120 | 28.1 |
| **Coxeter** | 28 | **0** | 36.1 |
| Tutte 8-cage | 30 | 144 | 46.5 |
| Dyck | 32 | 60 | 60.1 |
| F38A | 38 | 516 | 130.7 |

Hamilton cycles come in orbits of the automorphism group. The Petersen graph has 120 automorphisms and the Coxeter graph 336, so the random average amounts to a small fraction of one full orbit, and zero is no surprise. An arc-transitive cubic graph has at most 48n automorphisms (Tutte), while the average grows like (4/3)^(n/2). From about n = 90 on, dozens of full orbits are expected. This fits an exception list that stops early. It does not cover graphs with exponentially many automorphisms, and symmetric graphs are not random.

## 6. Where a counterexample could still be

- Not at order 47 or below, not cubic with at most 1,280 vertices, not cubic arc-transitive with at most 10,000.
- It satisfies all cut and comb conditions with room to spare (Corollary 4).
- If it is cubic, it is not made of small pieces joined by few edges.
- Least tested: valencies 4 and 5 with 48 or more vertices, and cubic graphs above 1,280 vertices that are neither arc-transitive nor covered by the project's theorems.

**For the other attempts.** A proof has to use more than connectivity and must fail for Petersen and Coxeter. Neither is a Cayley graph, so arguments that use a regular group action are not contradicted by them.

## 7. Files

- `lean/Obstructions/SymmetryCuts.lean`: Theorem 1 (`mader`, `fractional_hamilton`, `one_tough`), Theorem 2 (`comb_of_three_edge_connected`, `comb_cubic`), Theorem 3 (`comb_general`). Nothing assumed.
- `lean/Obstructions/CliqueBlocks.lean`: Theorem 5(a) (`hamiltonian_of_even`), nothing assumed. Theorem 5(b) (`hamiltonian_of_blocks`) takes the two-trees theorem of Nash-Williams and Tutte as an explicit hypothesis, `TwoTrees`. It is not proved in Lean here.
- `lean/Obstructions/HamiltonOrCombs.lean`: the Lemma (`blocks_of_small_cut`), nothing assumed, and Corollary 4 (`hamiltonian_or_combs`), which takes the theorem of van den Heuvel and Jackson as an explicit hypothesis, `SmallCutTheorem`.
- `search/`: `all_small.cpp` with `dump.g` (section 4, small orders), `check_exceptions.py` (second search), `cubic_solve.cpp` with `gen.g` and `prim.g` (large graphs), `check_cycle.py`, `count.cpp` with `small.py` (section 5). [`search/README.md`](search/README.md) has the commands.
