# Lean proofs: exploding one point, degree at least 16

[`../../EXPLODE_SHARP.md`](../../EXPLODE_SHARP.md). Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| Theorem, \|K\| odd, d ≥ 16 | `ExplodeSharp.hamilton_cycle_of_even` | `Main.lean` |
| the same with a and b exchanged | `ExplodeSharp.hamilton_cycle_of_even'` | `Main.lean` |
| Corollary, K = 1, \|bc\| even, at least 8 | `ExplodeSharp.hamilton_cycle_of_free_even` | `Main.lean` |

`Count.lean` is the count for abstract systems of triples of degree 2n with n ≥ 26, `Small.lean` the one for 14 ≤ n ≤ 25 (section 5 of the page), `Twelve.lean` the one for n = 12 (section 6), `Eight.lean` the one for n = 8 and n = 10 (section 7), `Tree.lean` applies it to the group. The 2-factor and its cycles come from [`../Explode`](../Explode).

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
