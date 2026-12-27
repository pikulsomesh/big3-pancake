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

Theorem 3 uses another loop than Theorems 1 and 2, the walk (cabaca)² of [SIX_POINTS.md](../../SIX_POINTS.md). Its files:

| file | content |
|---|---|
| `Switch.lean`, `Arcs.lean`, `Many.lean` | switching along a closed walk that may leave several cycles, and joining them |
| `SixWords.lean`, `SixLoop.lean`, `Six.lean` | the six points; `hamilton_six`: a forest in the quotient gives a Hamilton cycle |
| `SixRots.lean`, `SixForest.lean` | dividing by the rotations that fix two neighbours |
| `SixPairs.lean`, `SixFar.lean`, `SixEight.lean` | which pairs of the six points are neighbours |
| `SixCount.lean` | the forest for 8 or more neighbours; uses `FaceSmall.no_normal_of` |
| `SixTable.lean`, `SixData.lean`, `SixSmall.lean` | tables for 4, 6 and 7 neighbours, and why 1, 2, 3 and 5 do not occur |

`SixData.lean` is written by [`make_six_tables.py`](../../make_six_tables.py). The program is not trusted: `Data.Ok` and `Forest` state what is checked, and `decide +kernel` checks it.

Other files: `Lift.lean` lifts a forest of triples from a quotient whose kernel is inverted by a and b. `Diamond.lean` states the forest behind Theorem D on its own, for any contracted set as in `TheoremD.Tight`; its proof is copied from `TheoremD.core`.

Not in Lean: the table of relations in section 2 of SHORT_RELATIONS.md, the remark that the families reach every degree, and all of section 5, which is open.

Checks: Lean 4.35.0, mathlib commit `56a005855`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts every file here. They were compiled by calling `lean` directly, not through `lake`.
