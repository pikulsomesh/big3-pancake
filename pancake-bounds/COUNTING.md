# The counting part (`many_places`)

**No bound below 4n/3 is proved here.** This is one of several parts of an attempt at such a bound.

## Statement
`lean/PancakeBounds/ThreeRules.lean` states it as `ManyPlaces`. `ThreeMany.lean` proves it: `theorem many_places : ManyPlaces`.

Letters are the integers `0 ≤ x < n`, and `p x` is the letter directly above `x`. The line is cut into intervals of length `H`, and each interval has a phase in Z/3.
`Rules` lists when a group of three letters, a double group or a direct place can be made. It is a **hypothesis** of `many_places`, not a theorem of these files.
Assume that few letters lie directly above a neighbour, and that `p` has no cycles of length at most 100. Then there are phases for which a fixed share of the letters starts a *place*.
A place is three groups of consecutive classes, one after another in one window, or one direct place. The window length is bounded, and `H` is as large as we like compared with it.

## Proof
| files | content |
|---|---|
| `ThreeNear`, `ThreeNear5`, `ThreeNear6`, `ThreeNear8` | local steps, for letters that are near each other |
| `ThreeCount` | `zone_false`: the count inside one zone |
| `ThreeFar`, `ThreeFar4`, `ThreeFar6` | local steps, for letters in two intervals |
| `ThreeFarCount` | `far_count`: nearly all letters have no far neighbour |
| `ThreeLoc` | `Rules.loc`, `avg`: a place depends on few phases, so suitable phases give many places at once |
| `ThreeRigid` | `zone_sub`, `rigid`: what a block without places looks like |
| `ThreeBlock`, `ThreeScale`, `ThreeScale2` | `one_scale`: the count at one scale |
| `ThreeMany` | choice of the scale, `many_places` |

## Checks
Each file was compiled, and `leanchecker` passes on each module. `#print axioms many_places` lists only `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no `native_decide`. A full `lake build` was not run, and no person has reviewed the proof.

## What is missing for a bound
- `Rules` from the finite lists (`ShapeLists.lean`, see [`SHAPES.md`](SHAPES.md)).
- The theorem that turns many places into saved flips.
- The assembly of these parts.
