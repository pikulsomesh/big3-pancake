# Lean proof: closed chains of 3 or 4 hexagons, first version

[`../../SHORT_CHAINS.md`](../../SHORT_CHAINS.md), without 3-chains. For 3-chains this folder has a first version with a condition on the turns; the version stated on the page is in [`../SmallTurns`](../SmallTurns/README.md). Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| first version of the Theorem | `ShortChains.hamilton_cycle_of_short_chain` | `Theorem1.lean` |
| Theorem without 3-chains | `ShortChains.hamilton_cycle_of_four_chain` | `Theorem1.lean` |
| first version of the Corollary | `ShortChains.hamilton_cycle_of_common` | `Corollary.lean` |

In the statements `Common a D J` says that two different points have at most J common neighbours, `Turn a b c D τ` that every turn of a 3-chain is at least τ, and `NoChain r a b D` that there is no chain of at most r hexagons.

| file | content |
|---|---|
| `Plane.lean`, `Curve.lean`, `Switch.lean`, `Cycles.lean` | 4-chains: the curve, the 2-factor, its cycles |
| `Clusters.lean`, `Bags.lean`, `Main.lean` | 4-chains: special cycles, bags, from a tree to a Hamilton cycle |
| `Triangle.lean`, `Bands.lean`, `Special.lean` | 3-chains: the curve, the overlapping pairs, the cycles |
| `Choice.lean`, `Few.lean`, `Reduce.lean`, `Three.lean` | 3-chains: one hexagon for each special cycle, their number, bags, from a tree to a Hamilton cycle |
| `../BagTree/Count.lean`, `Points.lean`, `Tree.lean` | the tree on bags, `BagTree.exists_tree_on_bags` |

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
