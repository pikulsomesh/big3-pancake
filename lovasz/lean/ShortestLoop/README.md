# Lean proofs for SHORTEST_LOOP.md

This folder proves every theorem, corollary and lemma of [`../../SHORTEST_LOOP.md`](../../SHORTEST_LOOP.md). Nothing published is assumed. In particular Theorem T no longer needs Theorem 4.1 of Cimasoni and Reshetikhin: the quadratic form is built directly.

Section 6 of that page is an outline with open gaps, not a claim, so it has no Lean version. The computer tests of section 5 are not covered either.

## Statements

The setting is `Odd3 a b c χ`: `a`, `b`, `c` are different involutions of a finite group and the parity `χ` is −1 on each, so the Cayley graph is bipartite. `OddOrders a b c` says that |ab|, |ac| and |bc| are odd. The page has |ab| = 3; the results below hold for any odd |ab|, and Theorem Q′ for any orders at all.

| page | Lean | file |
|---|---|---|
| Theorem Q | `theorem_Q` | `ThmQ.lean` |
| Theorem Q′ | `theorem_Q'` | `ThmQ.lean` |
| Corollary (shortening) | `shortest_loop`, `even_loop_not_bdry` | `ThmQ.lean` |
| Theorem T: q(x + y) = q(x) + q(y) + x·y | `q_add`, `qForm` | `ThmT.lean` |
| Theorem T: value on loops, on simple cycles, symmetry | `q_loops`, `q_cycle`, `q_translate` | `ThmT.lean` |
| the intersection form is nondegenerate | `inter_nondeg` | `ThmT.lean` |
| Corollary 1 | `crossing_loops` | `ThmT.lean` |
| Corollary 2 | `even_loop_exists`, `q_ne_zero`, `count_classes` | `Even.lean` |
| Lemma R | `lemma_R1`, `lemma_R2`, `all_two` | `LemmaR.lean` |

## Definitions to read

- `IsLoops a b c χ π`: a set of disjoint loops is a permutation π that fixes an element or sends an even g to gab or gac. The loops are the cycles of π. The number of steps is `π.support.card`, the number of loops is `Multiset.card π.cycleType`, and `parity π` is their sum mod 2.
- `edges a b c π`: the edges of the loops, as a function of (element, letter) with values mod 2.
- `bdry a b c f₁ f₂ f₃`: the boundary of a set of faces. The faces are the cosets of ⟨a, b⟩, ⟨a, c⟩ and ⟨b, c⟩.
- `Homologous`: the sum of two sets of edges is such a boundary. `H1 a b c` is cycles modulo boundaries, the first homology group mod 2 of the surface in its usual description by vertices, edges and faces. The surface itself is not constructed as a topological space.
- `inter`: the intersection number, given by a formula: the number of elements at which the first cycle uses `c` and the second uses `b`, mod 2. That this is the topological intersection number is said here in words only. Lean proves that it is well defined on homology, symmetric, bilinear and nondegenerate.
- `left`: which vertices have their `a`-edge on the left. The letters a, b, c are in anticlockwise order at even elements and in clockwise order at odd ones.
- In `count_classes` the number g is defined by dim H₁ = 2g.

## Idea of the proof

Put all pairs (vertex, letter) on a line, the three pairs of a vertex next to each other. Draw every edge as an arc above the line that joins its two pairs. For a set z of edges with an even number at each vertex let q(z) be the number of crossings among its arcs, plus two simple correction terms (`QF` in `Form.lean`), mod 2.

1. q is quadratic. When its polar form is written out, the contributions of two different vertices cancel, because each has an even number of edges. What is left is the intersection number (`QF_add`).
2. For one closed cycle, draw also the short arcs at its vertices below the line. The two families of arcs form one closed curve, and counting inversions along it gives (crossings) + (arcs run to the left) = 1 (`pairs_shift`). So q is given by the length and the turns (`Cyc.QF_eq` in `Cycle.lean`). For a loop of λ steps the value is λ + 1, and for a face with 2j edges it is j + 1.
3. Boundaries have intersection number 0 with every cycle. So adding a face with 2j edges changes q by j + 1, which is Theorem Q′, and Theorem Q if all j are odd.
4. q does not depend on the order of the vertices on the line (`QF_ord`), nor on which class is called even (`QF_flip`), so it is invariant under the group.

## Checks

- Lean 4.35.0, mathlib commit `56a005855`. No `sorry`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for all theorems in the table, and `leanchecker` accepts all files.
- The files were compiled by calling `lean` directly. `lake build` was not run, because the download of prebuilt mathlib is blocked in our environment.
- No independent expert has compared the Lean statements with the page.
