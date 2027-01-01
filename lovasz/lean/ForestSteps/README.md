# Steps towards the forest, in Lean

Machine-checked versions of all results of [`lovasz/FOREST_STEPS.md`](../../FOREST_STEPS.md). Nothing published is assumed. No independent expert has reviewed the statements.

| result | Lean | file |
|---|---|---|
| Lemma K: if l = \|ac\| and m = \|bc\| are odd, W does not separate the surface | `lemma_K`, `lemma_K_graph` | [`LemmaK.lean`](LemmaK.lean), [`Main.lean`](Main.lean) |
| Corollary of Lemma K: f(B) ≥ 1 | `outside_connected`, `crossing`, `crossing_graph` | [`Outside.lean`](Outside.lean), [`Main.lean`](Main.lean) |
| Lemma M: f(B) ≥ m if 1 ≤ \|B\| ≤ d/2 | `lemma_M` | [`SmallSets.lean`](SmallSets.lean) |
| Lemma N: translates are equal or disjoint, and s > 2d/9 − 1 | `lemma_N1`, `lemma_N2` | [`SmallSets.lean`](SmallSets.lean) |
| Corollary of section 2: a short loop gives (Z2) and a Hamilton cycle | `corollary_short` | [`Main.lean`](Main.lean) |

As the page says, none of this proves the forest in general. Section 3 of the page lists what is missing.

## How the statements are put

- **The surface.** Lean does not build it as a topological space. Its faces are the triangles g⟨a, b⟩ and the l-gons g⟨a, c⟩, and the arc from gD to gaD has the triangle and the l-gon of g on its two sides. `lemma_K` says: a colouring of the faces that changes only across arcs of W is constant. The arcs of W are e–ea with e ∈ E = ⟨aba, c⟩. This is the statement that the surface without W is connected.
- **Counting.** A triple is counted once for each of the six elements of its hexagon, as in [`HardCase`](../HardCase/README.md). So m on the page is 3|D| in Lean.
- **"Consecutive points"** in the Corollary of Lemma K: for every g there are j and n > 0 such that, for 0 ≤ i < l, the point g(ac)^(j+i)D is outside Z exactly if i < n.
- **Lemmas M and N** are proved for any set Z that satisfies (Z1). Lemma N needs only that Z is invariant under a subgroup E with at least |Z| elements.

## The proofs

- **Lemma K** does not follow the page. The page counts corners and uses the Euler characteristic. Lean uses the quadratic form of [`ShortestLoop`](../ShortestLoop/README.md): if W separated the surface, W would be the boundary of a set of faces, and `even_loop_not_bdry` rules that out for a loop with an even number of steps when all three orders are odd. The work is in showing that the colours around the points of W fit together (`around`, `lemma_K_aux`).
- The Corollary and Lemmas M and N follow the page. In Lemma N, Lean bounds the triples at the points of Z by m for each point. The page has a slightly better bound, which is not needed.

## What to read to trust it

| definition | file | meaning |
|---|---|---|
| `turn`, `loopGroup`, `loopPoints` | [`HardCase`](../HardCase/README.md) | t = abac, E = ⟨aba, c⟩, the points of W |
| `tri`, `nbrs`, `Z1`, `Z2`, `outGraph` | [`HardCase`](../HardCase/README.md) | the triple of g, the neighbours of a point, the two conditions, the graph on the points outside Z |
| `cut` | `SmallSets.lean` | f(B) |
| `Cand`, `Least`, `tr`, `stab` | `SmallSets.lean` | the sets B in (Z2); a smallest one with least f; translates; the stabiliser in E |

The table of computer tests in section 4 of the page is not covered. The files were compiled one by one with `lean`. `lake build` was not run, because the mathlib cache could not be reached.
