# Lean proof: large |bc| without a condition on the size of the group

[`../../NO_CHAIN_LARGE.md`](../../NO_CHAIN_LARGE.md). Nothing published is assumed.

| result | Lean |
|---|---|
| Theorem 1 (1), (2) | `NoChainLarge.hamilton_cycle_of_noShort`, `NoChainLarge.hamilton_cycle_of_free_large` in `All.lean` |
| Theorem 2 (1), (2) | `NoChainLarge.hamilton_cycle_of_noShort_overlap`, `NoChainLarge.hamilton_cycle_of_odd_overlap_large` in `OverlapMain.lean` |

Section 3 of the page says what the other files contain.

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all modules, one by one.
