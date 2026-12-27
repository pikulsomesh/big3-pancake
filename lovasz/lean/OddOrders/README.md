# Lean proof: large |bc|, any parity, no very short relations

[`../../ODD_ORDERS.md`](../../ODD_ORDERS.md). Nothing published is assumed.

The Theorem is `OddOrders.hamilton_cycle_of_noShort` in `Main.lean`. Condition (G) is `OddOrders.NoShort` in `Chain.lean`. The version with a and b exchanged is not stated; exchange the names.

| file | content |
|---|---|
| `Chain.lean` | condition (G), closed chains of hexagons, turns |
| `Short.lean`, `Norm.lean` | a short cycle with a wide turn; a shortest one has no short chords |
| `Curve.lean` | the curve through its points and the third points U |
| `Switch.lean`, `Cycles.lean` | the 2-factor, its cycles, the two directions |
| `Free.lean` | the number of cycles, the untouched hexagons, how a tree gives one cycle |
| `Count.lean` | the count that gives the tree, for an abstract system of triples |
| `Points.lean`, `Tree.lean` | the tree in the group |
| `Main.lean` | the Theorem |

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
