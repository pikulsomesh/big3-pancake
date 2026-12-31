# Lean proofs: exploding one point, degree at least 52

[`../../EXPLODE_SHARP.md`](../../EXPLODE_SHARP.md). Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| Theorem, \|K\| odd, d ≥ 52 | `ExplodeSharp.hamilton_cycle_of_even` | `Main.lean` |
| the same with a and b exchanged | `ExplodeSharp.hamilton_cycle_of_even'` | `Main.lean` |
| Corollary, K = 1, \|bc\| even, at least 26 | `ExplodeSharp.hamilton_cycle_of_free_even` | `Main.lean` |

`Count.lean` is the count for abstract systems of triples, `Tree.lean` applies it to the group. The 2-factor and its cycles come from [`../Explode`](../Explode).

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
