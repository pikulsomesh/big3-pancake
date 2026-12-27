# Lean proof: overlaps with a reflection, and overlaps with short relations

[`../../ODD_OVERLAP.md`](../../ODD_OVERLAP.md), Theorems 3 and 4. Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| Theorem 3 | `OddShort.theoremB` | `TheoremB.lean` |
| Corollary of Theorems 1 and 3 | `OddShort.hamilton_cycle_of_odd_overlap` | `TheoremB.lean` |
| Theorem 4 | `Reflection.theoremC`, for \|bc\| odd `Reflection.theoremC_odd` | `Main.lean` |
| Theorem 4 for K₀ = 1 | `Reflection.hamilton_cycle_of_reflection` | `One.lean` |

| file | content |
|---|---|
| `Parity.lean`, `Curve.lean`, `Bands.lean`, `Cycles.lean`, `Heal.lean`, `Odd.lean` | Theorem 4: the closed chain of two hexagons, the 2-factor, no rings, odd number of cycles |
| `Tree.lean`, `Reduce.lean`, `Choice.lean`, `Pick.lean`, `Assemble.lean` | Theorem 4: the tree and the hexagons for special cycles |
| `Multi.lean`, `MultiSplit.lean` | lifting a tree when several cycles have more than one lift |
| `Setup.lean`, `Short3.lean`, `Chain3.lean`, `Four.lean`, `FourBags.lean` | Theorem 3: chains of 3 and of 4 hexagons in the quotient |

The comments call these results Theorems B and C.

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
