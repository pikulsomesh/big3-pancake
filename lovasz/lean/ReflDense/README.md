# Lean proof: overlaps with a reflection, without a condition on common neighbours

[`../../OVERLAP_LARGE.md`](../../OVERLAP_LARGE.md), Theorem 4. Nothing published is assumed.

| result | Lean, in `Main.lean` |
|---|---|
| \|bc\| odd, \|bc\|/\|K₀\| ≥ 10¹⁴² | `ReflDense.hamilton_cycle_of_reflection_odd` |
| any parity, few common neighbours of points on a common hexagon | `ReflDense.hamilton_cycle_of_reflection_few` |

| file | content |
|---|---|
| `Alg.lean`, `Few.lean` | for \|bc\| odd, points on a common hexagon have at most 2\|bc\|^(3/4) common neighbours |
| `Combine.lean`, `Numbers.lean`, `Lines.lean`, `Contra.lean` | no obstruction to a tree, if two points may be on two lines |
| `Choice.lean`, `Long.lean`, `Pick.lean` | hexagons for the special cycles |
| `Third.lean`, `Extend.lean`, `Bags.lean` | points over many bands, the tree |
| `Lift.lean` | the lift from G/K₀ to G |

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all modules, one by one.
