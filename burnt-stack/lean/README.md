# Lean proof: sorting the all-burnt stack, even n

**Not a new result.** The value is due to Laurent Pierre ([arXiv 1601.06278](https://arxiv.org/abs/1601.06278)). This folder is a machine-checked version of the proof in [`../PROOF.md`](../PROOF.md), together with the lower bound of Josef Cibulka ([arXiv 0901.3119](https://arxiv.org/abs/0901.3119), Theorem 1).

**Nothing published is assumed.** The written proof cites Cibulka's lower bound. Here it is proved as well.

## What is proved

```lean
theorem fewest_even {n : ℕ} (h : Even n) (hn : 24 ≤ n) :
    (∃ ks, Solves n ks ∧ ks.length = 3 * n / 2 + 1) ∧
    (∀ ks, Solves n ks → 3 * n / 2 + 1 ≤ ks.length) ∧
    fewest n = 3 * n / 2 + 1
```

In words: for every even n ≥ 24, turning −1, −2, …, −n into 1, 2, …, n takes exactly 3n/2 + 1 flips.

Two parts that may be useful alone:

- `lower_bound`: for every n ≥ 2, odd or even, at least (3n + 2)/2 flips are needed. This is Cibulka's bound ⌊3(n+1)/2⌋. It fails for n = 1, where one flip is enough.
- `Star.step`: a sequence with the property (*) for n gives one for n + 4 with 6 more flips, again with (*).

## What to read to trust it

Lean checks the proof. A reader only has to check the statement and these short definitions: `rn` (`Potential.lean`), `flip`, `flips` (`LowerBound.lean`), `seg`, `sorted`, `allBurnt` (`Insertion.lean`), `Solves`, `fewest` (`Main.lean`).

## Files in `BurntStack/`

| file | content |
|---|---|
| `Change.lean` | the arithmetic of the lower bound: three times the potential changes by at most 4 |
| `Potential.lean` | consecutive neighbours in a list, and what reversal does to them |
| `LowerBound.lean` | Cibulka's potential, and the bound for each flip |
| `Insertion.lean` | the step from n to n + 4 |
| `Main.lean` | the values at both ends, the sequences for n = 24 and 26 (Jäger and Oijid), the theorem |

The property (*) used here is slightly weaker than in the written proof: only the pancakes at the three marked cuts matter.

## What is not covered

Odd n, even n below 24, and the computer searches described in the main README of this folder.

## Checks

- Lean 4.35.0, mathlib commit `56a005855`. No `sorry`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
- Lean's separate `leanchecker` accepts all compiled files.
- The files were compiled by calling `lean` directly. The `lake` commands below were not run here, because the download of prebuilt mathlib is blocked in our environment.

```
cd burnt-stack/lean
lake exe cache get
lake build
```
