# Lean proofs: sorting with the three longest flips

Machine-checked proofs of the theorems in [`../THEOREM.md`](../THEOREM.md), [`../BURNT_BOUNDS.md`](../BURNT_BOUNDS.md) and [`../computer-tests/README.md`](../computer-tests/README.md). They use only Lean's library mathlib.

**This does not settle the conjectures of Sawada and Williams.** Whether the exact minimum can be computed in polynomial time stays open for plain and for burnt stacks.

## What is proved

| Written statement | Lean theorem | File in `Sorting/` |
|---|---|---|
| Plain bounds: 2M − 1 ≤ d ≤ 2M + O(n log² n) | `plain_bounds` | `Plain.lean` |
| How M is computed | `fewestSwaps_formula` | `Formula.lean` |
| Burnt bounds: 2S\* − 1 ≤ d ≤ 2S\* + O(n log² n) | `burnt_bounds` | `Burnt.lean` |
| How S\* is computed by minimum cuts | `fewestC_by_min_cuts`, `net_small` | `MinCut.lean` |
| One model for plain and burnt (computer tests, section 2) | `head_model`, `burnt_side` | `HeadModel.lean` |
| The order of the sweeps does not matter (section 4) | `sweeps_perm` | `SweepOrder.lean` |
| Bound for the number of carries (section 5) | `carries_le` | `Carries.lean` |

The two main statements:

```lean
theorem plain_bounds {n : ℕ} (hn : 3 ≤ n) {p : List ℕ} (hp : p ~ range' 1 n) :
    (∃ w, SortsPlain n p w ∧ w.length = fewestFlips n p) ∧
    (∃ q, SwapChain (fewestSwaps n p) p q ∧ SortedCircle n q) ∧
    2 * fewestSwaps n p ≤ fewestFlips n p + 1 ∧
    fewestFlips n p ≤ 2 * fewestSwaps n p + 172 * n * Nat.clog 2 n ^ 2

theorem burnt_bounds {n : ℕ} (hn : 3 ≤ n) {p : List ℤ} (hp : IsBurntStack n p) :
    (∃ w, SortsBurnt n p w ∧ w.length = fewestBurntFlips n p) ∧
    (∃ w, SortsBurnt n p w ∧ w.count (n - 2) = fewestC n p) ∧
    2 * fewestC n p ≤ fewestBurntFlips n p + 1 ∧
    fewestBurntFlips n p ≤ 2 * fewestC n p + 172 * n * Nat.clog 2 n ^ 2
```

`Nat.clog 2 n` is log₂ n rounded up. The first two lines of each say that the minima are really attained. The constant 172 is what this proof gives. No effort was made to lower it.

## What to read to trust it

Lean checks the proofs, so a reader only has to check the statements and the definitions they use. For the bounds these are the short ones at the top of `Plain.lean` (`flip`, `SortsPlain`, `fewestFlips`, `CircleSwap`, `SwapChain`, `SortedCircle`, `fewestSwaps`) and of `Burnt.lean` (`bflip`, `burntSorted`, `IsBurntStack`, `SortsBurnt`, `fewestBurntFlips`, `fewestC`).

## What is not covered

- **Running times.** The written theorems say "in polynomial time". Lean's library has no ready notion of running time that fits, so this word is not formalized. What Lean does prove is what the claim rests on:
  - M(p) is the least of 2n explicit sums (`fewestSwaps_formula`).
  - S\*(p) comes out after n(n − 1) minimum cuts in each of two directions, on networks with n nodes and capacities of at most 4n (`fewestC_by_min_cuts`, `net_small`).
- **The minimum cut method itself.** That minimum cuts can be found quickly is a classical published result. It is an open hypothesis of `fewestC_by_min_cuts`: the theorem holds for any function `solve` with `IsMinCutSolver n solve`. `exists_solver` shows that there is one. No axiom is hidden.
- **That the sort within the upper bound is found quickly.** Lean proves that it exists.
- Everything marked as computed, tested or open in the three documents.

## Where the Lean proof differs from the written one

No gap was found in the written proofs. Some steps are done in another way because it is shorter in Lean:

- The sort itself splits the circle by size again and again (as in quicksort) in place of merging sorted parts.
- The lower bound for the best lift uses "every third pancake helps" in place of a closest pair.
- The bounds hold from n = 3 on.

## Files

| file | content |
|---|---|
| `Affine.lean` | arrangements on an unrolled circle, crossings, one swap |
| `Walk.lean` | the walker, travelling and sweeps |
| `Sort.lean` | sorting the circle with few extra steps |
| `Lift.lean` | best lifts |
| `Model.lean` | flips as steps of the walker, bounds for both versions at once |

and the files in the table above.

## Checks

- Lean 4.35.0, mathlib commit `56a005855`. No `sorry`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for every theorem in the table.
- Lean's separate `leanchecker` accepts all compiled files.
- The formula for M was run in Lean for all 120 stacks of 5 pancakes. It agrees with a direct search over swaps in Python.
- The files were compiled by calling `lean` directly. The `lake` commands below were not run here, because the download of prebuilt mathlib is blocked in our environment.

```
cd sorting/lean
lake exe cache get
lake build
```
