# Lean proofs: exploding one point

[`../../EXPLODE.md`](../../EXPLODE.md). Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| Theorem | `Explode.hamilton_cycle_of_rotations` | `MainEven.lean` |
| Corollary, K = 1 | `Explode.hamilton_cycle_of_free_even` | `Main.lean` |
| \|K\| odd, d ≥ 42,000 | `Explode.hamilton_cycle_of_even` | `Main.lean` |
| the same with a and b exchanged | `Explode.hamilton_cycle_of_even'` | `Main.lean` |
| \|K\| even | `Explode.hamilton_cycle_of_even_inter` | `MainEven.lean` |

| file | content |
|---|---|
| `Switch.lean`, `SwitchEven.lean` | the 2-factor after the explosion and its cycles, \|K\| odd and even |
| `Count.lean`, `CountEven.lean`, `Double.lean` | the count that gives the tree, for abstract systems of triples |
| `Points.lean`, `Tree.lean`, `TreeEven.lean` | the tree in the group |

The statements use only mathlib's definitions: the degree d is the size of the set of cosets xaD with x in D = `closure {b, c}`. The theorems for \|K\| even are not stated with a and b exchanged; exchange the names.

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
