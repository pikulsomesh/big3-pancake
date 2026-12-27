# Lean proof: short relations without a condition on common neighbours

[`../../DENSE.md`](../../DENSE.md). Nothing published is assumed.

| result | Lean, in `Main.lean` |
|---|---|
| Theorem 1 | `Dense.hamilton_cycle_of_chain` |
| Corollary | `Dense.hamilton_cycle_of_large` |
| Theorem 2 | `Dense.hamilton_cycle_of_colCommon` |

| files | content |
|---|---|
| `Defs.lean` | pure and mixed values, common neighbours of two points on a hexagon |
| `Tree*.lean` | few common neighbours, and a small mixed value (`hamilton_cycle_of_few_common`, `hamilton_cycle_or_many_common`) |
| `Exact*.lean` | almost exact sets are near exact ones (`Lines.exact_set`, `exact_near`) |
| `Alg*.lean` | counting pure and mixed values (`even_pure_of_not_colCommon`, `pure_one_of_many`) |
| `Ring*.lean` | a small even pure value (`hamilton_cycle_of_short_ring`) |

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all 30 modules, one by one.
