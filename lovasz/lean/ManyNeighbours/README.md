# Lean proof: 4-chains without a condition on common neighbours

[`../../MANY_NEIGHBOURS.md`](../../MANY_NEIGHBOURS.md), sections 1 and 2. Nothing published is assumed. The Theorem is `ManyNeighbours.hamilton_cycle_of_four_chain` in `Main.lean`.

| file | content |
|---|---|
| `Choice.lean` | the choice of the 4-chain by the pigeonhole principle |
| `Group.lean`, `Lines.lean` | hexagons as lines with three points; the cycles of the 2-factor as bags of points |
| `Count.lean` | the min-max account, for an abstract system of triples |
| `Geo.lean`, `Arith.lean`, `Combine.lean` | the lower bound for A, the inequalities, the tree |
| `Extremal.lean` | the last shape is impossible |
| `Main.lean` | the Theorem |

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
