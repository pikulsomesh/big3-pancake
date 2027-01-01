# Lean proofs: exploding one point, degree at least 12

[`../../EXPLODE_SHARP.md`](../../EXPLODE_SHARP.md). Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| Theorem, \|K\| odd, d ≥ 12 | `ExplodeSharp.hamilton_cycle_of_even` | `Main.lean` |
| the same with a and b exchanged | `ExplodeSharp.hamilton_cycle_of_even'` | `Main.lean` |
| Corollary, K = 1, \|bc\| even, at least 6 | `ExplodeSharp.hamilton_cycle_of_free_even` | `Main.lean` |
| K = 1, every even \|bc\| (section 9) | `ExplodeSharp.hamilton_cycle_of_free_even_all` | `AllEven.lean` |

`Count.lean` is the count for abstract systems of triples of degree 2n with n ≥ 26, `Small.lean` the one for 14 ≤ n ≤ 25 (section 5 of the page), `Twelve.lean` the one for n = 12 (section 6), `Eight.lean` the one for n = 6, 8 and 10 (sections 7 and 8), `Tree.lean` applies it to the group. The 2-factor and its cycles come from [`../Explode`](../Explode).

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
