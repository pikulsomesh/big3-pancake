# Sorting the all-burnt stack: the even case

**Result.** Let T(n) be the least number of prefix flips that take the burnt stack −Iₙ = [−1, −2, …, −n] (sizes in order, every burnt side up) to Iₙ = [1, 2, …, n]. Then

> **T(n) = 3n/2 + 1 for every even n ≥ 24.**

Jäger and Oijid (2026) proved T(n) = (3n+3)/2 for every odd n ≥ 19. For even n ≥ 14 they showed that T(n) is 3n/2 + 1 or 3n/2 + 2, found that n = 24 and n = 26 take the smaller value, and named the choice between the two as the one open case. Together with their theorem, the result above gives

> **T(n) = ⌊3(n+1)/2⌋ for every n ≥ 23.**

This is best possible: an exhaustive search here shows that the formula fails at n = 22, where T(22) = 35.

This is about one particular stack, not the largest number of flips over all burnt stacks, and not the original unburnt pancake number.

## What rests on what

| Statement | Status |
|---|---|
| T(n) ≥ ⌊3(n+1)/2⌋ for all n | Proved by Cibulka (2011), Theorem 1. Used here, not re-derived. |
| 37 flips suffice for n = 24, and 40 for n = 26 | Sequences published by Jäger and Oijid (2026), checked here by replay. |
| If a sequence has property (*), there is one for n + 4 with 6 more flips, again with (*) | New. Proved in [PROOF.md](PROOF.md). |
| The sequences for n = 24 and n = 26 have property (*) | New. Checked by `check.py`. |
| T(n) = 3n/2 + 1 for even n ≥ 24 | Follows from the four lines above. |
| No sequence with 3n/2 + 1 flips for even n from 4 to 22 | Exhaustive computer search here (`search_rotation.cpp`), using Cibulka's 4/3 bound on the gain per flip. Not a hand proof. |
| T(22) = 35 | The search above, plus the upper bound of Jäger and Oijid. |

The proof has not been reviewed by anyone outside this project. We found no earlier solution of the even case in a literature search on 26 December 2026, but that does not rule one out.

## Why the result follows

37 = 3·24/2 + 1 and 40 = 3·26/2 + 1. Each insertion step raises n by 4 and the number of flips by 6, which keeps the count at exactly 3n/2 + 1. Starting from n = 24 and n = 26, it reaches every even n ≥ 24. Cibulka's lower bound for even n is the same number.

The sequences for n = 28 and n = 30 in `solutions.txt` were found here before we saw the published ones for 24 and 26. They give a second, independent start for the same argument (even n ≥ 28).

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

- J. Cibulka, "On average and highest number of flips in pancake sorting", *Theoretical Computer Science* 412 (2011). Preprint: https://arxiv.org/abs/0901.3119
- G. Jäger and N. Oijid, "Exact number of flips required to sort a burnt stack of pancakes" (2026), version 2. https://arxiv.org/abs/2601.09447
- M. Heydari and I. H. Sudborough, "On the diameter of the pancake network", *Journal of Algorithms* 25 (1997).
- OEIS A078942, values of T(n) for n ≤ 27. https://oeis.org/A078942 (as read on 26 December 2026 it still lists 38 and 41 for n = 24 and 26, which the sequences above improve to 37 and 40)
