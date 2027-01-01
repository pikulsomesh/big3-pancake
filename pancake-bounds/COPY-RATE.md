# The flip rate of repeated stacks

For a stack s of n pancakes let d(s) be the least number of prefix flips that sort s. Let s^k be k copies of s on top of each other, where the pancakes of each copy are bigger than those of the copy above it.

**Theorem** ([`CopyRate.lean`](lean/PancakeBounds/CopyRate.lean)).

1. d(s^k)/k converges as k grows (`rate_tendsto`). Call the limit c(s), the rate of s. For every k, d(s^k) ≥ k c(s) − 4 (`rate_mul_le`).
2. Let g(n) be the largest rate of a stack of n pancakes. Then g(n)/n converges, and the limit is its supremum L* (`best_tendsto`).
3. L* ≤ liminf P(n)/n, and 13/12 ≤ L* ≤ 4/3 (`Lstar_le_liminf`, `le_Lstar`, `Lstar_le`).

`copy_rate` puts 2 and 3 into one statement.

**This does not settle whether P(n)/n converges.** L* is the best rate that copies of one stack can reach. The worst stacks need not look like copies of anything, so L* may be smaller than the limit inferior of P(n)/n.

**Whose results.** The bounds 13/12 (Daniil Shapko) and 4/3 (Qin, Sun and Wang) are theirs and are used here as proved in this folder. The rest is short and uses Fekete's lemma on subadditive sequences from mathlib. We do not claim that it is new.

**What would be enough** (`P_tendsto_iff`). P(n)/n converges to L* exactly when some nearly worst stacks save almost nothing by being repeated: for every ε > 0 there is a stack s of n ≥ 1 pancakes with d(s) ≥ (limsup P(n)/n − ε) n and c(s) ≥ d(s) − ε n. This is open.

**An example** (`shapko_rate`). The rate of Shapko's block `1 9 3 6 12 4 7 10 2 8 11 5` is exactly 13. So copies of this block alone give 13/12 and not more.

## What to read to trust the statement

`flips`, `SortsIn` and `P` in `Basic.lean`, `cost` in `Average.lean`, and `copies`, `rate`, `best` and `Lstar` in `CopyRate.lean`. `exists_best` confirms that the largest rate belongs to some stack, and `bdd_best` that the supremum is over a bounded set.

## Proof

**1. One stack on top of another** (`cost_atop`). Put A on top of B, with the pancakes of B bigger. Then d ≤ d(A) + d(B) + 4. Sort A. Turn over the whole stack, so that B comes to the top upside down, and turn over B. Sort B, turn over B, and turn over the whole stack.

**2. The rate exists.** By 1, d(s^k) + 4 is subadditive in k. By Fekete's lemma (d(s^k) + 4)/k converges to its infimum. So c(s) exists, and k c(s) ≤ d(s^k) + 4 for every k. In particular, a computed value d(s^k) only gives an upper bound for c(s).

**3. Leaving pancakes out never raises d** (`cost_sub`). Delete the same pancakes from every stack on the way and renumber the rest. The same holds for copies, so it never raises c either (`rate_sub`). Adding one pancake at the bottom gives g(n) ≤ g(n + 1) (`best_mono`).

**4. Copies of copies** (`rate_copies`). (s^m)^k = s^(km), so c(s^m) = m c(s). Hence g(mn) ≥ m g(n) (`mul_best_le`).

**5. Convergence of g(n)/n.** Fix n. By 3 and 4, g(N) ≥ ⌊N/n⌋ g(n) for every N, so the limit inferior of g(N)/N is at least g(n)/n. This holds for every n, and no g(N)/N is above the supremum.

**6. Comparison with P** (`le_P_of_best`). Take ⌊N/n⌋ copies of a stack of n pancakes with the largest rate. By 2, P(N) ≥ ⌊N/n⌋ g(n) − 4. So liminf P(N)/N ≥ g(n)/n for every n.

**7. At most 4/3** (`rate_le_four_thirds`). d(s^k) ≤ P(kn) ≤ (4/3 + ε) kn + C for every ε > 0. Divide by k and let k grow: c(s) ≤ (4/3 + ε) n for every ε, so c(s) ≤ 4n/3.

**8. At least 13/12** (`shapko_lower`, `bad_eq`). Shapko's bad stack is one pancake, then m copies of his block, then one pancake, and it needs 13m flips. By 1, the m copies alone need at least 13m − 8. So the rate of the block is at least 13. It is not more, because 13 flips sort one block that lies under a sorted part (`block_flips`).

`P_tendsto_iff`: if such stacks exist, then L* ≥ c(s)/n ≥ limsup P(n)/n − 2ε for every ε, and 3 of the theorem gives the limit. In the other direction take the stacks with the largest rate.
