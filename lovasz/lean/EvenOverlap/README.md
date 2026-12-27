# Lean proof: a reflection in the overlap that is central modulo rotations

[`../../OVERLAP_LARGE.md`](../../OVERLAP_LARGE.md), Theorem 5. Nothing published is assumed.

| file | content |
|---|---|
| `Central.lean`, `CentralReach.lean` | after exploding one point there are two cycles over each pair of neighbours |
| `CentralTree.lean` | the tree |
| `CentralMain.lean` | Theorem 5, `EvenOverlap.hamilton_cycle_of_central_reflection` |
| `Parity.lean` | for \|bc\| and v even, exploding one point always leaves an odd number of cycles, `EvenOverlap.odd_cycles_explode` |

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all modules, one by one.
