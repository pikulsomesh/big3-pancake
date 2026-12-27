# Lean proofs: a face that is the set of all neighbours of a point

Theorems A, B, C and D of [`../../VERTEX_LINK.md`](../../VERTEX_LINK.md). Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| Theorem A | `VertexLink.theoremA` | `Theorems.lean` |
| Theorem B | `VertexLink.theoremB` | `Theorems.lean` |
| Theorem C, for every normal subgroup N of G inside ⟨bc⟩ | `VertexLink.theoremC` | `Overlap.lean` |
| Theorem D | `VertexLink.theoremD` | `Theorems.lean` |
| Lemma 1 and 1' (one cycle on the points of Z) | `VertexLink.Link.good` | `Cycle.lean` |
| Lemma 4, for any two hexagons that cross on the face | `VertexLink.Cross.good` | `Cross.lean` |
| Lemma 5 (the graph of twin pairs) | `VertexLink.Cls.twin_one`, `Cls.pairs`, `Pairs.surf` | `Twin.lean`, `TwinGraph.lean` |
| Lemma 6 (the number of lifted cycles is odd) | `VertexLink.Over.odd_card` | `LiftParity.lean` |
| Lemma 7 (joining an odd number of cycles) | `VertexLink.Gather.good`; `Copies.reach_copies` if Z has more cycles than there are copies | `Gather.lean` |
| the lift of a 2-factor and forest from G/N to G | `VertexLink.Over.hamilton_of_plan` | `Lift.lean` |
| Lemma 2 and Theorem 0, when the counting allows it | `VertexLink.Cls.plan_of_parts` | `Main.lean` |
| Lemma 3 (sets with few neighbours, \|bc\| = 8, 10) | `VertexLink.Surf.many_nb` | `Atom.lean` |
| inequalities (B), (C), (D), (E), (G) of section 4 | `Surf.bound_B`, `bound_C`, `bound_D`, `ins_sq`, `bound_G` | `Graph.lean` |

Definitions to read besides mathlib's own:

| definition | file | meaning |
|---|---|---|
| `Setup a b c j` | `Theorems.lean` | the group and its relations: (ab)³ = 1, (bc)ʲc commutes with a, 3j ≡ 2 mod \|bc\|, \|bc\| even, ⟨bc⟩ ∩ a⟨bc⟩a = 1 |
| `common a D x y` | `Theorems.lean` | the number of common neighbours of two points; points are the cosets of D = ⟨b, c⟩ |
| `NumbersA`, `NumbersB`, `NumbersD` | `Theorems.lean` | the conditions on \|bc\| and common neighbours in Theorems A, B, D; used for G/N in Theorem C |
| `Twin a D x y` | `Twin.lean` | the points x and y have the same neighbours |
| `FaceAny.Arc a D x y` | `FaceAny/Group.lean` | x and y are neighbours: x = gD and y = gaD for some g |

Files:

| file | content |
|---|---|
| `Cycle.lean` | toggling the face ⟨a, c⟩ and switching three hexagons; works for every triple of hexagons in the position of Lemma 1' |
| `Graph.lean` | the counting, for any arc-transitive graph whose links are cycles; no group with three involutions is used |
| `Numbers.lean` | why the inequalities exclude too many parts; `smallCheck_all` is the finite check for \|bc\| = 22, 24, …, 48, done by `decide +kernel` |
| `Atom.lean` | Lemma 3: smallest sets with few neighbours do not exist |
| `Small.lean` | the numbers for \|bc\| = 8 and 10 |
| `Points.lean` | section 1: links of points, and the face visits the neighbours of one point |
| `Gather.lean` | switching q copies of one hexagon |
| `LiftParity.lean` | the sum modulo 2 along the edges at Z |
| `Lift.lean` | `Plan`: a 2-factor with one cycle on Z and a forest; lifting it to a group above |
| `Main.lean` | a good place for the hexagons, the forest, and the plan for Theorems A and B |
| `Cross.lean` | toggling the face and switching two hexagons that cross on it |
| `TwinNumbers.lean` | the numbers for Theorem D; `twinCheck_all` and `cutCheck_all` are the finite checks for \|bc\|/2 = 8, …, 63 |
| `TwinCount.lean` | the counting in the graph of twin pairs |
| `TwinGraph.lean` | from the graph of points to the graph of pairs |
| `Twin.lean`, `TwinMain.lean` | twins in the group, the two hexagons, and the plan for Theorem D |
| `Theorems.lean` | the setting as a statement about groups; Theorems A, B, D |
| `Overlap.lean` | Theorem C |

The forest comes from `ShortRel.diamond_forest`, the counting of Theorem D for a contracted set Z.

Not in Lean: the remark that infinitely many groups satisfy Theorem D, and the examples and tests on the page.

Checks: Lean 4.35.0, mathlib commit `56a005855`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts every file here. They were compiled by calling `lean` directly, not through `lake`.
