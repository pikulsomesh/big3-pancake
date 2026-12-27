# Lean proof: closed chains of 3 or 4 hexagons, final version

[`../../SHORT_CHAINS.md`](../../SHORT_CHAINS.md), sections 1 and 2. Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| Theorem | `SmallTurns.hamilton_cycle_of_short_chain` | `Main.lean` |
| Corollary | `SmallTurns.hamilton_cycle_of_common` | `Main.lean` |
| Theorem without 3-chains | `ShortChains.hamilton_cycle_of_four_chain` | `../ShortChains/Theorem1.lean` |

| file | content |
|---|---|
| `Algebra.lean` | the Lemma on the turns of a 3-chain, the choice of the chain |
| `Heal.lean` | no rings: every cycle of the 2-factor consists of whole old cycles |
| `Choice.lean`, `Reduce.lean` | one hexagon for each special cycle, bags, from a tree to a Hamilton cycle |
| `Main.lean` | the case \|ac\| = 3 from `Order3`, the Theorem |

`../ShortChains/` has the first version, with a condition on the turns of 3-chains and a larger constant. Most of its files are used here.

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
