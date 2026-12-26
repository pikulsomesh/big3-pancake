# Lean proofs: a power of abac that commutes with ab

Theorems 1 to 3 of [`../../SHORT_RELATIONS.md`](../../SHORT_RELATIONS.md). Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| Theorem 1 (lifting the loop) | `ShortRel.hamilton_of_quotient` | `Loop.lean` |
| Lemma E (the number of points stays even) | `ShortRel.even_quot` | `Final.lean` |
| Theorem 2 (aba inverts c(ab)c) | `ShortRel.hamilton_of_inverting` | `Final.lean` |
| Theorem 3 (aba commutes with c(ab)c) | `ShortRel.hamilton_of_commuting` | `Final.lean` |

Definitions to read besides mathlib's own:

| definition | file | meaning |
|---|---|---|
| `big a b c q` | `Main.lean` | the subgroup ⟨b, c, (abac)^q⟩; its cosets are the points of the quotient by (abac)^q |
| `degree a b c q` | `Main.lean` | the number of cosets x·a·⟨b, c, (abac)^q⟩ with x ∈ ⟨b, c⟩ |
| `Loop`, `turn`, `loopPoints`, `JoinsAll` | `HardCase` | see [its page](../HardCase/README.md); used only in Theorem 1 |

Other files: `Few.lean` has the forest for few loop points, from `FaceSmall.forest`; family 2 needs degree 30 for it. `Odd.lean` has the forest for the 8 loop points when bc has odd order; it uses `Tutte.ArcTr.connectivity`. `Lift.lean` lifts a forest of triples from a quotient whose kernel is inverted by a and b. `Diamond.lean` states the forest behind Theorem D on its own, for any contracted set as in `TheoremD.Tight`; its proof is copied from `TheoremD.core`.

Not in Lean: the table of relations in section 2, the rest of family 2 ([SIX_POINTS.md](../../SIX_POINTS.md)), the remark that the families reach every degree, and all of section 5, which is open.

Checks: Lean 4.35.0, mathlib commit `56a005855`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts the seven files. They were compiled by calling `lean` directly, not through `lake`.
