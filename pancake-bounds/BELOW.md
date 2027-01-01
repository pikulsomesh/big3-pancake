# Fewer than 4n/3 flips for every large stack

**Paper:** Somesh Mohapatra, "Pancake sorting with fewer than 4n/3 flips", preprint (2027, not refereed), [doi.org/10.5281/zenodo.25875757](https://doi.org/10.5281/zenodo.25875757).

## Statement
`lean/PancakeBounds/BelowFourThirds.lean`:

```lean
theorem below_four_thirds : ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ n : ℕ, (P n : ℚ) ≤ (4 / 3 - δ) * n + C
```

`P n` is the largest number of prefix reversals that a stack of `n` pancakes can need ([`Basic.lean`](lean/PancakeBounds/Basic.lean)). `sort_below_four_thirds` says the same for each stack. Nothing is assumed: no open statement and no published theorem is a hypothesis.

What it does not give: `δ` is not computed, and the proof only gives an extremely small one (balls with up to 6^50 letters occur in it). It says nothing about whether `P n / n` converges, and it is not a fast sorting method.

The proof was found and written by Claude. The author of this repository has reviewed it; no independent expert or referee has. A search on 2027-01-01 (arXiv listings through OpenAlex, Hexagon, Zenodo, GitHub, and the papers that cite Qin, Sun and Wang) found no other bound below 4n/3. That does not show that there is none. It builds on the joining lemma and the plan of Qin, Sun and Wang, [arXiv 2612.29200](https://arxiv.org/abs/2612.29200), whose bound is 4n/3 + o(n).

## Idea
1. In the 4n/3 plan the letters are cut into triples: one single and one pair each. A pair costs one extra flip, so the plan costs `n + n/3`. Which letters are the singles is the *phase*, a number mod 3.
2. A *group* at a letter `m` makes one block of the three letters `m - 1, m, m + 1`. Behind it the phase has moved by one. Three groups one after another bring the phase back, and the layout then has one block fewer: one flip saved.
3. Whether the block can be made depends on what lies above `m`. Single letters in the way are released into blocks of their own, at no cost. This needs 27 small cases, checked by lists.
4. If few letters lie next to a neighbour already, a fixed share of all letters starts a place where three such groups fit, for suitable phases. A group may be replaced by a *double group*, two groups of the same class with a shifted pair between them. In one special position a single larger shape, a *direct place*, saves the flip by itself.
5. Places that are far enough from each other do not disturb each other, so a fixed share of them is used at the same time.
6. If many letters already lie next to a neighbour, these pairs are glued, and the older bound for glued pairs is below 4n/3 by itself.

## The proof in words
- [`BELOW-COUNT.md`](BELOW-COUNT.md): layouts, the small lists, and why there are enough places (steps 1 to 6).
- [`BELOW-PLAN.md`](BELOW-PLAN.md): the plan theorem, that is, why a layout can be carried out when some rows are chosen late.

Both texts were written before the Lean proof, and each says at the top who checked it. Lean arranges some steps differently, and where the texts and Lean differ, Lean counts.

## Where it is in Lean
| part | files | main theorem |
|---|---|---|
| small lists, step 3 | `Shape*`, see [`SHAPES.md`](SHAPES.md) | `pair_good`, `s0_good`, .. |
| joining when the rows are chosen late | `LongInput`, `Mix`, `JoinWindow`, `JoinWinClock`, `JoiningW` | `joining_windows` |
| layouts to flips, steps 1 and 2 | `Transfer*`, `Adapt*`, `ThreeLay`, `ThreeFair` | `Dat.plan` |
| when a group can be made, step 3 | `ThreeIns`, `ThreeGd`, `ThreeRule`, `ThreeNew`, `ThreeFree`, `ThreeStuck`, `ThreeHold` | `rules_hold` |
| counting, step 4 | [`COUNTING.md`](COUNTING.md) | `many_places` |
| places far from each other, step 5 | `ThreePick`, `ThreePiece`, `ThreeGlob` | `pick_far`, `place_piece`, `dat_fine`, `dat_count` |
| neighbours, step 6, and the largest pancake at the bottom | `ThreeStack` | `of_common`, `P_of_last` |
| constants | `ThreeBelow`, `BelowFourThirds` | `below`, `below_four_thirds` |

The files `Place`, `PlacePick`, `PlaceStart` are from an earlier attempt and are not used.
