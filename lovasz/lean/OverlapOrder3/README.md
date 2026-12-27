# Lean proof: (ac)³ in the overlap

[`../../OVERLAP_LARGE.md`](../../OVERLAP_LARGE.md), Theorems 2 and 3, and [`../../ODD_DEGREE.md`](../../ODD_DEGREE.md), Theorem 3. Nothing published is assumed.

| file | content |
|---|---|
| `Abac.lean` | the points of the walk (abac)ᵏ are different |
| `Main.lean` | Theorem 2, `OverlapOrder3.hamilton_of_abac` |
| `Pattern.lean` | Theorem 3, `OverlapOrder3.hamilton_of_pattern` |
| `Points.lean`, `Short.lean`, `Pure.lean`, `Split.lean`, `Split2.lean` | cuts of the hexagon map: small cuts, no cycles of length 2 and 4, cuts off the walk |
| `Forced.lean`, `Cost.lean`, `Count.lean`, `Count2.lean` | the parity formula with four prescribed hexagons |
| `Seven.lean`, `Far.lean` | seven hexagons far from the walk, and a set `J` that contains four of them |
| `Lift.lean`, `Quot.lean`, `Cycle.lean` | the set `J` moved to a larger quotient, and the edges of its Hamilton cycle |
| `Exception.lean`, `Large.lean` | the exception for large `m'`, `OverlapOrder3.hamilton_of_cube_mem` |

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` for the theorems above lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all modules, one by one.
