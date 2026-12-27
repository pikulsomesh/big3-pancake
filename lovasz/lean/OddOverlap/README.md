# Lean proof: overlaps of odd order

[`../../ODD_OVERLAP.md`](../../ODD_OVERLAP.md), Theorems 1 and 2. Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| Theorem 1 | `OddOverlap.theoremA` | `Main.lean` |
| the same for any normal ⟨(bc)ⁿ⟩ of odd order | `OddOverlap.hamilton_cycle_of_noShortMod` | `Main.lean` |
| Theorem 2, walks | `OddOverlap.hamilton_of_core_walk`, `hamilton_of_even_core_walk` | `Walks.lean` |
| Theorem 2, forests | `OddOverlap.hamilton_of_forest`, `hamilton_of_forest_two` | `Walks.lean` |

| file | content |
|---|---|
| `Step.lean` | the Lemma: switching g lifts of one hexagon |
| `Contract.lean`, `Lift.lean`, `Quot.lean` | lifting a tree of hexagons, also when one cycle is split |
| `TreeA.lean` | the tree of `OddOrders` with fewer usable hexagons |

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
