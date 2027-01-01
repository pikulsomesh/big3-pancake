# Sorting burnt pancakes with the three longest flips: bounds and a fast method

**Status.** This does not settle the conjecture. It proves that the least number of flips can be computed in polynomial time up to an error of O(n log² n), while the number itself can be of order n². The exact value stays open. The proof was written by an AI (Claude). The author of this repository has reviewed it; no independent expert or referee has. A second AI session re-derived sections 1 to 5, tested them with its own checker and found no gap. The code `near_optimal_sort.py` checks the statements as described in section 6.

**Lean.** The bounds in (b), and that S\* comes out of a fixed number of minimum cuts, are machine-checked in [`lean/`](lean/README.md). The running times are not part of the Lean proof.

**The conjecture** (Sawada and Williams 2016, Conjecture 2). The least number of flips that sorts a burnt stack, using only burnt flips of the top n, n − 1 and n − 2 pancakes, can be computed in time polynomial in n. We found no paper that settles it (search of 26 December 2026).

Write A, B, C for the three flips, d for the least number of flips that sorts a given stack, and S\* for the least number of C flips in any sort of it (A and B free). Let n ≥ 3.

> **Theorem.** (a) S\* can be computed in polynomial time.
> (b) 2S\* − 1 ≤ d ≤ 2S\* + O(n log² n), and a sort within the upper bound can be found in polynomial time.

Everything below also holds for plain stacks with P = n in place of P = 2n. The plain case was worked out independently in another thread of this project (`THEOREM.md`, pull request 15), with a different treatment of lifts.

## 1. The walker

Write the burnt stack p on a circle of 2n places as p₁ … pₙ −p₁ … −pₙ, with a walker in a gap, facing a direction. The stack is what the walker reads in the n places ahead. A flip of n − k pancakes (k = 0, 1, 2) is this move: turn round, step over k entries, and if k = 2 swap the two entries stepped over (and their opposite copies). For example, B turns p₁ … pₙ into −pₙ₋₁ … −p₁ pₙ, which is what is read backwards after stepping back over −pₙ.

So steps go left and right in turn, A and B only move the walker, and C also swaps two neighbours. Unroll the circle to a line: place i + n holds the negative of place i. A swap at gap c (between places c − 1 and c) then happens at all gaps c + mn.

The stacks reached from the sorted one by A and B alone form one cycle of length 4n (2n gaps, two directions), so such a stack is sorted in at most 2n flips.

## 2. Lifts

Fix one of the two reading directions for the sorted circle. The pancake in place i has a target place tᵢ, known modulo P = 2n. A *lift* is a choice eᵢ = tᵢ + P kᵢ with kᵢ any integer, extended by e_{i+n} = eᵢ + n. A sort moves each pancake along the line to a definite target, up to one common shift, and so picks a lift. The common shift does not matter, because the walker can turn the sorted circle freely.

The map i ↦ eᵢ is an affine permutation, up to that shift. The least number of adjacent swaps that sorts it is its number of inversions,

    ℓ(e) = Σ_{i<j} c_ij,    c_ij = | ⌊(i − j)/n⌋ − ⌊(eᵢ − eⱼ)/n⌋ |,

and any swap of two neighbours that are in the wrong order lowers it by exactly 1. Hence **S\* = min ℓ(e)** over both directions and all k ∈ ℤⁿ, with no constraint on k: the zero-sum condition of affine permutations only fixes the common shift.

## 3. Proof of (a)

As P is a multiple of n, c_ij = |a_ij − (P/n)(kᵢ − kⱼ)| for an integer constant a_ij. This is a convex function of kᵢ − kⱼ. A sum of such functions is L♮-convex, and two standard facts apply. If k is not a minimiser, then raising or lowering some set X of the kᵢ by 1 lowers ℓ. Lowering X is the same as raising its complement, as only differences count. The best X is found by a minimum cut, since the function of X is submodular with pairwise terms.

Start from k = 0. There ℓ ≤ n(n − 1), and each round lowers ℓ by at least 1. So O(n²) minimum cuts suffice. ∎

**Lemma 1.** In a lift with ℓ(e) = S\*, all displacements Dᵢ = eᵢ − i differ by less than 2P.

*Proof.* Suppose Dᵢ − Dⱼ ≥ 2P. Replace eᵢ by eᵢ − P and eⱼ by eⱼ + P, and put w = P/n. For two pancakes x, y with D_x − D_y ≥ P, pancake x overtakes at least w copies of y, and lowering D_x − D_y by P lowers their count by exactly w. In every other case a change of P raises the count by at most w. Let m be a third pancake. As (Dᵢ − D_m) + (D_m − Dⱼ) ≥ 2P, one of the two terms is at least P, so that count falls by w and the other rises by at most w. The count for the pair i, j falls by 2w. So ℓ falls, a contradiction. ∎

## 4. Proof of the lower bound

C undoes itself, so a shortest sort never has two C flips in a row. With d flips it has at most (d + 1)/2 of them, and at least S\*. ∎

## 5. Proof of the upper bound

Take a lift with ℓ(e) = S\*. We only ever swap neighbours that are in the wrong order, so exactly S\* swaps are made. Call *extra* the number of flips beyond 2 per swap.

**Moving.** After a rightward swap at gap c the walker is at gap c + 1 and steps left next. It is ready for a leftward swap at gap c + δ after 2|δ| flips. The mirrored statement holds too. So going from one swap to the next at distance δ costs at most 2|δ| extra, if we do the next swap in the opposite direction, which we may always choose. Two cases are cheaper. The next swap at gap c + 2 in the same direction needs one A in between, so it has no extra. The next swap at gap c ± 1 in the opposite direction needs two flips in between, so its extra is 1.

**Exchanging blocks.** Let blocks of q and r neighbouring pancakes be such that each pancake of the first must pass each of the second. The qr swaps can be indexed by (u, v), 0 ≤ u < q, 0 ≤ v < r, with swap (u, v) at gap g − u + v, needing (u − 1, v) and (u, v − 1) first. The swaps with u + v = t form layer t. Their gaps are 2 apart, and the end gaps of consecutive layers differ by 1. Do the layers in order, sweeping right and left in turn. The first layer is a single swap, so it can be done in whichever direction the walker arrives. The extra is then at most q + r − 2, one for each change of layer.

**Merging.** Let two neighbouring sorted runs X, Y have total length L ≤ n. Let the ⌊L/2⌋ smallest targets be X₁ ∪ Y₁, where X = X₁X₂ and Y = Y₁Y₂. Every pancake of X₂ must pass every pancake of Y₁. Exchange these blocks, then merge X₁, Y₁ and X₂, Y₂ in the same way. Each merge of length L has a block exchange (extra at most L) and at most two moves between its parts (extra at most 2L each). Over all ⌈log₂ L⌉ levels the extra is O(L log L).

**Sorting the window.** Merge sort on places 0 … n − 1 has O(log n) levels of merges, so its extra is O(n log² n).

**Closing the circle.** Now the targets a₁ < … < aₙ in the window increase. If aₙ − a₁ < n, then nothing is in the wrong order anywhere, and the circle is sorted. Otherwise put h = ⌊n/2⌋. The next n places after the first h hold a_{h+1}, …, aₙ, a₁ + n, …, a_h + n, which are two sorted runs. Merge them, and take these places as the new window. Its largest target is aₙ or a_h + n and its smallest is a_{h+1} or a₁ + n. So the new span (largest minus smallest) is one of

    aₙ − a_{h+1},   aₙ − a₁ − n,   a_h − a_{h+1} + n,   a_h − a₁.

The third is less than n. The others are smaller than the old span by at least h, because the targets are distinct integers. By Lemma 1 the span is less than 2P + n = 5n at the start. So a bounded number of rounds (at most 12) brings it below n. Each round has extra O(n log n).

**Finishing.** The stack now differs from the sorted one by A and B flips only, so at most 2n more flips sort it. The total is 2S\* + O(n log² n). ∎

## 6. What was checked by computer

- The walker model against real burnt flips, on random walks for n = 3 to 7.
- S\* by minimum cuts against an exhaustive search: every burnt stack for n = 3, 4, 5 and a random sample of 4,000 for n = 6. The lower bound was checked on the same stacks.
- The sorting method: every output was replayed and sorts the stack, on the stacks above and on random burnt stacks with n = 10, 20, 40, 60.
- The same for plain stacks: all for n = 4, 5, 6, a sample of 4,000 for n = 7, and random ones for n = 10 to 60.

The method is built for the proof, not for short output. For random burnt stacks with n = 60 it used up to 1.76 times the lower bound.

## 7. What stays open

The exact minimum. Two facts, both from exhaustive search, show why S\* alone does not give it.

- d is not a function of S\*. For n = 8, stacks with S\* = 9 have d − 2S\* anywhere from −1 to 16. For n = 4 to 8 the largest d − 2S\* is exactly 2n, and stacks with S\* = 0 attain it.
- A shortest sort may need more than S\* swaps. For n = 7 the stack −1 3 2 7 6 5 4 has S\* = 8 and d = 26, and every shortest sort uses more than 8 C flips. The most seen for n = 7 is 5 more than S\*. The reason is that crossing two pancakes costs 2 flips with a swap and 4 without.

We have neither an exact polynomial algorithm nor a hardness proof. We do not know whether the error O(n log² n) can be brought down to O(n), although the data for n ≤ 8 would allow d ≤ 2S\* + 2n.
