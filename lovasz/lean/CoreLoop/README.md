# Lean proofs: loops that close up modulo a normal subgroup of ⟨bc⟩

[`../../CORE_LOOPS.md`](../../CORE_LOOPS.md). Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| a and b act alike, so a inverts K (Lemma) | `CoreWalk.conj_a` | `Gadget.lean` |
| one cycle passes through all points of the walk (Proposition, case of one cycle) | `CoreWalk.good_col` | `Gadget.lean` |
| Theorem 1, case 1 | `CoreLoop.hamilton_of_forest` | `Main.lean` |
| Theorem 1, case 2 | `CoreLoop.hamilton_of_forest_two` | `Main.lean` |
| Theorem 2 | `CoreLoop.hamilton_of_core_walk` | `Main.lean` |
| Theorem 2 for even r ≤ d/2, d ≥ 40 | `CoreLoop.hamilton_of_even_core_walk` | `Main.lean` |
| Proposition, any number of cycles | `CoreWalk.cycles`, `card_cycles` | `Cycles.lean` |
| a tree of hexagons gives one cycle | `one_cycle_of_tree`, `Split.one_cycle` | `Many.lean` |
| the tree exists for large degree | `exists_tree` | `Weights.lean` |
| Theorem 3 | `CoreLoop.hamilton_of_large_degree` | `Large.lean` |

Definitions to read besides mathlib's own:

| definition | file | meaning |
|---|---|---|
| `Data` | `Main.lean` | the hypotheses on the walk; `n` is \|bc\|/q |
| `Closes` | `Large.lean` | the same without the condition on the gcd |
| `turns` | `Gadget.lean` | ζ^(β − γ); `turns_eq` in `Main.lean` proves this |
| `pointsOf` | `Main.lean` | the points where the walk uses the letter `y` |
| `walk`, `walkPoints`, `JoinsAll`, `JoinsTwo`, `tri`, `nbrs` | `HardCase` | see [its page](../HardCase/README.md) |

Not in Lean: section 4, and the remark on the exception after Theorem 3.

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
