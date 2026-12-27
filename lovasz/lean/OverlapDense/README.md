# Lean proof: overlaps of odd order, without a condition on common neighbours

[`../../OVERLAP_LARGE.md`](../../OVERLAP_LARGE.md), Theorem 1 and its Corollary. Nothing published is assumed. The statements are `OverlapDense.hamilton_cycle_of_chain_mod` and `OverlapDense.hamilton_cycle_of_large_mod` in `Main.lean`.

| files | content |
|---|---|
| `Ears.lean`, `Lift.lean` | the lift from G/K when two points of one hexagon are on cycles of equal type (`ears_lift`) |
| `Strong.lean` | switching a tree of hexagons, with control of the final 2-factor |
| `Leaf.lean`, `Del.lean`, `Del4.lean` | the tree after two bags are removed |
| `Count.lean` | few points cannot meet all hexagons |
| the other files | such a hexagon exists in each case of DENSE.md (`exists_ears`) |

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all modules, one by one.
