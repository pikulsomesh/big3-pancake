# Lean proof: two faces joined by a grid

[`../../TWO_FACES.md`](../../TWO_FACES.md). Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| Theorem | `TwoFaces.hamilton_cycle_of_two_faces` | `Main.lean` |
| the case ⟨b, c⟩ ∩ a⟨b, c⟩a = 1, 2\|ac\| + 2 ≤ \|bc\| | `TwoFaces.hamilton_cycle_of_free` | `Main.lean` |
| the same with a and b exchanged | `TwoFaces.hamilton_cycle_of_free'` | `Main.lean` |

The 2l + 2 points are `TwoFaces.pts a b c l i`, `i < 2l + 2`, defined in `Loop.lean`.

`Toggle.lean` is reusable: a 2-factor given by the edges it leaves out at some points, where a point may lose several edges of the same letter. `Tog.arc` follows a point from one missing edge to the next, and `Tog.good` gives what is needed to join the rest by hexagons, once all touched elements are joined. `Loop.lean` has the points and the cycle for two faces.

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
