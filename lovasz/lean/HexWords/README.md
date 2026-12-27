# Lean proofs: Hamilton cycles that take one hexagon after another

[`../../HEXAGON_WORDS.md`](../../HEXAGON_WORDS.md) and [`../../RING_WORDS.md`](../../RING_WORDS.md). Nothing published is assumed.

| result | Lean | file |
|---|---|---|
| A closed word that visits every element is a Hamilton cycle | `HexWords.ham_of_word` | `Visits.lean` |
| Proposition | `HexWords.hamilton_of_steps` | `Main.lean` |
| Theorem 1 | `HexWords.hamilton_of_commuting_squares` | `Main.lean` |
| Corollary 2 | `HexWords.hamilton_of_square` | `Main.lean` |
| RING_WORDS.md, one ring | `HexWords.ring_prod`, `ring_covers` | `Rings.lean` |
| Closed words made of rings | `HexWords.Family.Rep.hamilton_of_rings` | `FamilyMain.lean` |
| Theorem A | `HexWords.Family.Rep.hamilton_odd` | `FamilyMain.lean` |
| Theorem A′ | `HexWords.Family.Rep.hamilton_twice_odd` | `FamilyMain.lean` |
| RING_WORDS.md, Theorem C | `HexWords.Family.Rep.hamilton_norm`, `HexWords.Family.C.RepC.hamilton`, `hamilton_FC` | `FamilyC.lean` |
| its order 144n² | `HexWords.Family.C.RepC.card` | `FamilyC.lean` |
| lines and gadgets | | `FamilyCModel.lean` |

`Rep n w a b c` says that a, b, c generate G and that an injective homomorphism sends them to the three pairs of maps in RING_WORDS.md. `repF` shows that such groups exist for all n and w. The last `example` is the group of order 3600.

`visits g L` is the set of elements met while reading the word `L` from `g`, without the end point. In `hamilton_of_steps` the directed cycle is a list `T` of steps, `true` for (ac)² and `false` for (bc)².

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all files.
