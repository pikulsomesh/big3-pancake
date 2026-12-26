# Sorting the all-burnt stack: the even case

**Not a new result.** After writing this we found that Laurent Pierre had already determined all of these values ([arXiv 1601.06278](https://arxiv.org/abs/1601.06278), first posted 2016, updated April 2025). What this folder adds is a different and short proof for even n, with a checker. Credit for the result belongs to Pierre.

**Statement.** Let T(n) be the least number of prefix flips that take the burnt stack −Iₙ = [−1, −2, …, −n] (sizes in order, every burnt side up) to Iₙ = [1, 2, …, n]. Then

> **T(n) = 3n/2 + 1 for every even n ≥ 24.**

This is about one particular stack, not the largest number of flips over all burnt stacks, and not the original unburnt pancake number.

**Lean.** The whole statement, with the lower bound, is machine-checked in [`lean/`](lean/README.md). No published result is assumed there.

## Who showed what

- **Pierre (2016, updated 2025):** T(n) = ⌈3n/2⌉ + 1 for every n ≥ 23, odd and even, and T(22) = 35. For even n he joins solutions for n₁ and n₂ pancakes into one for n₁ + n₂ − 2.
- **Jäger and Oijid (2026):** T(n) = (3n+3)/2 for odd n ≥ 19, and sequences for n = 24 and 26. Version 2 of their paper calls the other even n open; Pierre's paper covers them.
- **Here:** an insertion step that turns a suitable solution for n into one for n + 4 with 6 more flips, used to reprove the even case from n = 24 and 26.

## What rests on what

| Statement | Status |
|---|---|
| T(n) ≥ ⌊3(n+1)/2⌋ for all n ≥ 2 | Proved by Cibulka (2011), Theorem 1. Cited in PROOF.md, proved again in Lean. |
| 37 flips suffice for n = 24, and 40 for n = 26 | Published sequences (Jäger and Oijid), checked here by replay. |
| If a sequence has property (*), there is one for n + 4 with 6 more flips, again with (*) | Proved in [PROOF.md](PROOF.md). No outside review. We have not seen this step elsewhere. |
| The sequences for n = 24 and n = 26 have property (*) | Checked by `check.py`. |
| T(n) = 3n/2 + 1 for even n ≥ 24 | Known (Pierre). Reproved by the four lines above. |
| No sequence with 3n/2 + 1 flips for even n from 4 to 22 | Exhaustive computer search here (`search_rotation.cpp`), using Cibulka's 4/3 bound on the gain per flip. Agrees with Pierre. |

## Why the statement follows

37 = 3·24/2 + 1 and 40 = 3·26/2 + 1. Each insertion step raises n by 4 and the number of flips by 6, which keeps the count at exactly 3n/2 + 1. Starting from n = 24 and n = 26, it reaches every even n ≥ 24. Cibulka's lower bound for even n is the same number.

The sequences for n = 28 and n = 30 in `solutions.txt` were found by our own search and give a second start for the same argument (even n ≥ 28).

## Check it

```
python3 check.py solutions.txt 200
```

It uses only the Python standard library. It replays each sequence, compares its length with the lower bound, finds the witnesses of (*), and then applies the insertion step repeatedly, replaying every longer sequence in full up to the given n.

## How our sequences were found

Cibulka's bound comes from a potential that rises by at most 4/3 per flip. For even n, a sequence of 3n/2 + 1 flips must gain exactly 4/3 every time, which prunes the search heavily.

- **n = 28:** `search_random.cpp`, random starts followed by full search below each one. It took several minutes per solution on 4 cores.
- **n = 30:** the same search found nothing in about 35 minutes. The flips of a solution multiply to −1 (turn every pancake over), which commutes with every flip, so any rotation of a solution, and its reversal, is again a solution. Searching only for sequences that are mirror images of themselves (`search_mirror.cpp`) then found solutions in seconds.

## References

- L. Pierre, "Fortuitous sequences of flips of the top of a stack of n burnt pancakes for all n>24" (2016, version 2 April 2025). https://arxiv.org/abs/1601.06278
- J. Cibulka, "On average and highest number of flips in pancake sorting", *Theoretical Computer Science* 412 (2011). Preprint: https://arxiv.org/abs/0901.3119
- G. Jäger and N. Oijid, "Exact number of flips required to sort a burnt stack of pancakes" (2026), version 2. https://arxiv.org/abs/2601.09447
- M. Heydari and I. H. Sudborough, "On the diameter of the pancake network", *Journal of Algorithms* 25 (1997).
- OEIS A078942, values of T(n) for n ≤ 27. https://oeis.org/A078942 (as read on 26 December 2026 it still lists 38 and 41 for n = 24 and 26, which the sequences above improve to 37 and 40)
