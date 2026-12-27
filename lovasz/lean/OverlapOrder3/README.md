# Lean proof: (ac)³ in the overlap

[`../../OVERLAP_LARGE.md`](../../OVERLAP_LARGE.md), Theorems 2 and 3. Nothing published is assumed.

| file | content |
|---|---|
| `Abac.lean` | the points of the walk (abac)ᵏ are different |
| `Main.lean` | Theorem 2, `OverlapOrder3.hamilton_of_abac` |
| `Pattern.lean` | Theorem 3, `OverlapOrder3.hamilton_of_pattern` |

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all modules, one by one.
