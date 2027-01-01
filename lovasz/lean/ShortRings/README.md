# Shortest rings in Lean

Machine-checked versions of the results in [`lovasz/SHORT_RINGS.md`](../../SHORT_RINGS.md), and a Lean statement of its conjecture. Nothing published is assumed. No independent expert has reviewed the statements.

| result | Lean | status |
|---|---|---|
| Lemma 1: toggling a ring gives a 2-factor | `Ring.lemma_1` in [`Rings.lean`](Rings.lean) | proved |
| Lemma 2: the number of cycles and its parity | `Ring.lemma_2` in [`Lemma2.lean`](Lemma2.lean) | proved |
| Lemma 3: all 2-factors | `lemma_3`, `toggled_twoFactor`, `lemma_3_hamiltonian` in [`Factor.lean`](Factor.lean) | proved |
| Section 3: the conjecture | `ShortestRingConjecture` in [`Conjecture.lean`](Conjecture.lean) | **stated only, not proved** |
| Section 3: "So X has a Hamilton cycle" | `HasForest.hamiltonian`, `hamiltonian_of_conjecture` in [`Conjecture.lean`](Conjecture.lean) | proved: the conjecture would give a Hamilton cycle |

Not covered: the computer tests, and the remarks in section 4 on what a proof needs, such as the two patterns of loops with an even number of points.

## How the statements are written

- **Lemma 1** says that exactly one 2-factor leaves out the c-edges of the ring and no others, and agrees with the start on all hexagons off the ring. The start is the a-edges or the b-edges. This is what the text calls the unique way to match the other four vertices.
- **Lemma 2** is for the start from the b-edges, as in the text. The loop of the ring is a permutation π that is one cycle. Its number of steps is #a + 2·#(aba) + 3·#b. "Passes each point once" is `DistinctPts`. The count v − λ + 1 holds for every loop with distinct points, not only for rings (`cycles_toggled` in [`Count.lean`](Count.lean)).
- **Lemma 3**: a set of disjoint directed cycles of Cay(G⁺; ab, ac) is a permutation that sends each element it moves from g to gab or gac, with g even (`IsLoops`, from [`ShortestLoop`](../ShortestLoop/README.md)).
- **The conjecture** assumes |bc| ≥ 3 and |ac| ≥ 3. The text does not say so, but the program that tested it only looks at these groups. A forest that joins n cycles is written as (n − 1)/2 hexagons that join everything.

## What to read to trust it

| definition | file | meaning |
|---|---|---|
| `cay`, `TwoFactor`, `toggled` | `Factor.lean` | the Cayley graph; its 2-factors; the b- and c-edges with a set of loops toggled |
| `cycles` | `Count.lean` | the number of connected components |
| `ringPt`, `Ring`, `Toggles` | `Rings.lean` | the products c s₀ c s₁ ⋯; a ring; the result of toggling it |
| `shortSteps`, `aEdges` | `Rings.lean` | the number of sᵢ in {a, b}; the weights 1, 2, 3 |
| `Hexa` | `Rings.lean` | a, b, c are different odd involutions with (ab)³ = 1 |
| `cosetGraph`, `HasForest`, `Candidate`, `ShortestRingWorks` | `Conjecture.lean` | the parts of the conjecture |

The files were compiled one by one with `lean`. `lake build` was not run, because the mathlib cache could not be reached.
