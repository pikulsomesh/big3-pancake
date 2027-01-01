# Switching along loops, in Lean

Machine-checked versions of the results in [`lovasz/LOOP_SURFACE.md`](../../LOOP_SURFACE.md). Nothing published is assumed. No independent expert has reviewed the statements.

| result | Lean | file |
|---|---|---|
| Theorem P: 1 + corank cycles are left | `theorem_P`, `one_cycle_iff` | [`TheoremP.lean`](TheoremP.lean) |
| Theorem P: the homology has dimension r − λ − ℓ + 1 | `finrank_H1` | [`Cases.lean`](Cases.lean) |
| the form is well defined and symmetric | `inter_eq`, `inter_symm` | [`TheoremP.lean`](TheoremP.lean) |
| x·x counts the c-edges of x, mod 2 | `inter_self` | [`TheoremP.lean`](TheoremP.lean) |
| Section 3, cases 1 to 5 | `case_1` to `case_5`, `case_5_even` | [`Small.lean`](Small.lean) |
| Corollary: a Hamilton cycle | `corollary` | [`Corollary.lean`](Corollary.lean) |

## The surface in the statements

Lean does not build the surface S as a topological space. It uses the discs and how they are glued:

- `H1` is the first homology mod 2: functions on the glued edges with sum zero on every disc.
- `inter` is the intersection number. A curve x cuts each disc into regions. Give regions on two sides of x different colours (`Colour`). An arc of a second curve y, pushed a little off x, crosses x an odd number of times exactly if its two ends have different colours. `inter x y` adds these up. That this is the topological intersection number is explained in words only.
- `Conn` says that S is connected.
- That the boundary circles of S are the cycles of the new 2-factor is also in words only. It holds by construction, as the page says. `zCycles` counts the cycles of the 2-factor.

## The proof

It uses linear algebra in place of Lefschetz duality. If x is orthogonal to everything, its colouring can be changed by a constant on each disc so that the colours in the two discs agree along all edges that are not glued. So it becomes a function on the new cycles. Conversely every such function gives an x that is orthogonal to everything. Only the constant function gives x = 0.

The formula for x·x is not on the page in this form. Cases 2, 4 and 5 follow from it at once.

## What to read to trust it

| definition | file | meaning |
|---|---|---|
| `IsLoops` | [`ShortestLoop/ThmQ.lean`](../ShortestLoop/ThmQ.lean) | disjoint loops as a permutation π; a step starts at each element that π moves |
| `toggled` | [`ShortRings/Factor.lean`](../ShortRings/Factor.lean) | the b- and c-edges with the loops toggled |
| `H1`, `Colour` | [`Colour.lean`](Colour.lean) | the homology; colourings |
| `inter`, `interForm`, `Conn`, `zCycles` | [`TheoremP.lean`](TheoremP.lean) | the form; S is connected; the number of cycles left on Z |
| `SamePt`, `visited` | [`Cases.lean`](Cases.lean) | two steps visit the same point; the number λ |

Theorem P and the cases do not need (ab)³ = 1. The Corollary does, and it uses Theorem H of `EVEN.md` from [`HardCase`](../HardCase/README.md).

The files were compiled one by one with `lean`. `lake build` was not run, because the mathlib cache could not be reached.
