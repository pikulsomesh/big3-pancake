# Review of `../PROOF.md`

**Verdict.** No gap found. Every step was re-derived by hand, and the result agrees with programs written without looking at `big3_rule.c` or `check_proof.py`.

**What kind of review this is.** It was done by Claude, in a separate session from the one that wrote the proof. The two sessions are the same AI model and the reviewer had been told the rule and a short proof idea beforehand, so this does not replace a human referee or a formal proof.

## 1. What was checked by hand

| step | what was tried | result |
|---|---|---|
| Section 2, T-cycles = 2 × graph cycles | needs A and M to be fixed-point-free involutions and "(x, K) in S" unchanged by B and C | holds for n ≥ 5 |
| Section 2, reversal θ | θTθ = ρπρ rot⁻¹ = π⁻¹rot⁻¹ = T⁻¹ | holds |
| Lemma 1 | a circle with three or more acting beads | impossible: the first letter after deleting x is w₁ or w₂ |
| Lemma 2 | words starting with 1, where φ(1) = m enters the φ-loop | after m − 2 moves the letters 3 … m are in increasing cyclic order, then 1, 2 |
| Lemma 3 | start bead x at the end of the word; w a root and not a root; n met before the inserted trip | holds; the sets D(hᵢ) are disjoint and lower in the tree |
| Lemma 4 | a missed word or a word covered twice | each off-loop word lies under exactly one off-loop member of exactly one e_j |
| Lemma 5 | order of the n-states inside D(d₄) and D(c₄), and the images under θ | holds |
| Section 5 | table recomputed from Lemma 5, m odd and m even | holds |
| Smallest case, m = 4 | (e_j)₍ₘ₋₃₎ = (e_j)₁, empty range D((e_j′)₁) … D((e_j′)₍ₘ₋₄₎), φ(φ(j)) = j | all statements still make sense and hold |

## 2. A second argument that T₀ has two cycles on X

This replaces the covering part of Lemma 4 by counting.

1. Make a graph with one node per word of W, one node per pair of S₀, and an edge when the word belongs to the pair. There are m!/2 words. Each word is a non-root member of exactly one pair and each pair has m − 1 non-root members, so there are (m!/2)/(m − 1) pairs and m·(m!/2)/(m − 1) edges.
2. By Lemma 2 the graph is connected. Edges − nodes + 1 = 1, so it has exactly one independent loop.
3. Remove one pair e on that loop. What is left is a forest with m − 1 components. Switching on pairs in a forest always joins m *different* cycles into one, so each component carries one cycle of the walk on X.
4. Now switch e on. Its m beads lie on m − 1 cycles, with exactly one cycle used twice. Write its m-cycle as m − 1 transpositions so that the repeated bead comes last. The first m − 2 transpositions each join two cycles, leaving one. The last has both points on that one cycle and splits it in two.

So T₀ has exactly 2 cycles on X. ∎

## 3. Independent programs

| check | program | result |
|---|---|---|
| Walk with stacks and flips, marking every visited stack | `rulechk.c` | visits all n! stacks and returns, n = 5 to 12 |
| Negative control: same walk without the last gluing | `rulechk N drop` | correctly fails (n = 7: 4,616 of 5,040; n = 8: 36,680 of 40,320) |
| Order of the rotations along the cycles of T₀, traced step by step | `return_map.py` | matches Lemma 5 for n = 5 to 9; cycle lengths add up to n! |

    gcc -O3 -march=native -o rulechk review/rulechk.c && ./rulechk 10
    python3 review/return_map.py

The programs do not prove anything for large n. The proof does that.

## 4. Why the last gluing has to turn a circle over

For even n, no set S that keeps the direction of all circles can work, so some pair with x ∈ {1, 2, n} is needed when directions are fixed by n, 1, 2 as in section 3 of the proof.

*Reason.* On the (n − 1)! directed circles, T starts from (n − 1)! cycles, and each pair used composes it with an (n − 1)-cycle, which is an even permutation when n is even. The parity of the number of cycles therefore never changes. If directions were kept, the canonical half would start with (n − 1)!/2 cycles, an even number for n ≥ 5, and could never reach one.

The pair (n, (1 2 … m)) moves n across the gap between 1 and 2, which is exactly such a reversal.

## 5. Earlier claims by others

The first version of the proof said no earlier proof was found. A wider search found one public claim that predates this work, and earlier computations:

- **All n ≥ 4, 6 October 2026.** [Pull request 13759](https://github.com/the-omega-institute/trureturing/pull/13759) in `the-omega-institute/trureturing` (author AlyciaBHZ) claims a deterministic Hamilton cycle for every n ≥ 4 by a recursive construction. Its description calls it an ordinary mathematical proof and says a full Lean formalization is unfinished. Only the pull request page was read here, not the proof, so this review says nothing about whether it is correct.
- **n = 9 and 10.** The same project has pull requests whose titles announce witnesses for n = 9 ([13560](https://github.com/the-omega-institute/trureturing/pull/13560)) and n = 10 ([13580](https://github.com/the-omega-institute/trureturing/pull/13580)). Those pages could not be opened during this review.
- **n ≤ 9.** [A. Luo's 2026 REU report](https://math.indiana.edu/undergraduate/reu-summer-research-program/past-reu/2026/2026projects/austin-luo.pdf) reports computations supporting its Hamilton cycle conjecture for n ≤ 9.

So this repository should not claim the first proof, or the first cycles for n = 9 and 10, until these have been read. The explicit rule itself did not appear in anything found.

## 6. A side point: the diameter for n = 8

A fresh breadth-first search gives diameter 21 for flips (8, 7, 6) and 20 for (8, 6, 5), confirming the 21 in the report. The value 16 quoted there for the published paper came from an automated summary, and would contradict the same summary's statement that the smallest diameter for n = 8 is 20.
