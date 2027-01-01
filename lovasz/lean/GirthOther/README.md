# Girth 3, 4 and longer cycles, in Lean

Machine-checked versions of the results in [`lovasz/GIRTH_OTHER.md`](../../GIRTH_OTHER.md). No independent expert has reviewed the statements.

| result | Lean | file | assumed |
|---|---|---|---|
| Section 2: a connected cubic graph with exactly one 4-cycle at each vertex has a Hamilton cycle, and one that uses all other edges | `hamiltonian_of_one_square`, `exists_factor` | [`Square.lean`](Square.lean) | nothing |
| Girth 4: every connected cubic vertex-transitive graph of girth 4 has a Hamilton cycle | `hamiltonian_of_girth_four` | [`GirthFour.lean`](GirthFour.lean) | nothing |
| Section 3: the truncation of a cubic graph has a Hamilton cycle (path) exactly if the graph has one | `trunc_hamiltonian_iff`, `trunc_path_iff` | [`Truncation.lean`](Truncation.lean) | nothing |
| Corollary: girth 4 or 6 gives a Hamilton path | `path_of_girth_four_or_six` | [`Main.lean`](Main.lean) | `Girth6.PotocnikVidali`, the published classification for girth 6 |
| Section 4, item 1: isotropic means B symmetric; if Q vanishes too, B is alternating and k − 1 is even | `isotropic_iff`, `alternating_of_vanish`, `even_of_vanish` | [`Family.lean`](Family.lean) | nothing |
| Section 4, the guess for longer cycles | `LongCycleConjecture` | [`Main.lean`](Main.lean) | **conjecture, not proved** |

`hamiltonian_of_conjecture` proves only that the conjecture would give Hamilton cycles.

## Differences from the page

- The page takes the graphs of girth 4 from the classification of Potočnik and Vidali. Lean does not need it. If some vertex is on two 4-cycles, then either two vertices have the same neighbours and the graph is K₃,₃, or any two edges at a vertex are on a 4-cycle and the graph is the cube, or each vertex has exactly one "rung" (an edge that is on a 4-cycle with each of the other two edges). In the last case the other edges form one cycle, or two cycles that are joined at a square ([`Ladder.lean`](Ladder.lean)).
- `trunc` is defined for simple graphs. The page also allows parallel edges. For its example, two vertices with three parallel edges, the truncation is the triangular prism, and `prism_hamiltonian` covers it.
- The truncation theorems hold for every finite cubic graph, connected or not, with no symmetry.

## Not covered

The classification table of section 1 is published work. Of section 4, items 2 and 3, the remark on parity and the computed tables have no Lean version. They explain why a method fails or report tests. That a suitable family exists for every k is not formalized either.

## What to read to trust it

| definition | file | meaning |
|---|---|---|
| `kCycles`, `OneCycle`, `Link` | `Square.lean` | the cycles of length k as sets of edges; every vertex is on exactly one; an edge on none |
| `TwoReg` | `Switch.lean` | exactly two edges at each vertex |
| `trunc` | `Truncation.lean` | the truncation, on pairs (vertex, edge at it) |
| `HasHamPath` | `Paths.lean` | there is a Hamilton path, in mathlib's sense |

`IsHamiltonian` and `girth` are mathlib's.

The files were compiled one by one with `lean`. `lake build` was not run, because the mathlib cache could not be reached.
