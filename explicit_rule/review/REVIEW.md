# Review of `../PROOF.md`

**Verdict.** No gap found. Every step was re-derived by hand, and the result agrees with programs written without looking at `big3_rule.c` or `check_proof.py`.

**What kind of review this is.** It was done by Claude, in a separate session from the one that wrote the proof. The two sessions are the same AI model and the reviewer had been told the rule and a short proof idea beforehand, so this does not replace a human referee. Since this review was written, the theorem has also been proved in Lean ([`../lean`](../lean/README.md)).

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

## 5. Earlier work by others

The first version of the proof said no earlier proof was found. That was wrong. Checked on 26 December 2026:

**The all-n result was already claimed, and now has a public Lean proof.** The project [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing) announced a construction for every n ≥ 4 on 6 October 2026 ([pull request 13759](https://github.com/the-omega-institute/trureturing/pull/13759)). Its repository, read at commit `8f4fbd5b7` (26 December 2026), also contains a Lean version. The final theorem is `native_all_sizes_hamiltonian_cycle` in `D5/S3/Combinatorics/Graph/PrefixReversal/NativeAllSizes.lean`.

| question | finding |
|---|---|
| Is it the same statement? | Yes. For every m ≥ 3 it gives a Hamilton cycle in the Cayley graph on permutations of m + 1 labels, with generators the reversals of the first m + 1, m and m − 1 positions. That is the conjecture for every n = m + 1 ≥ 4. |
| Are there visible holes? | A text search of the 106 files it depends on found no `sorry`, no added axiom and no `native_decide`. The rebuild below confirms this. |
| Did we rebuild it? | **Yes, on 26 December 2026, and it checks.** All 106 files of commit `8f4fbd5b7` compile with Lean 4.35.0 and mathlib `56a005855`, compiled from source. The final theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Lean's separate `leanchecker` tool also accepted every one of the 106 compiled files. |
| Is the statement what it seems? | We restated the conjecture with our own definition of the flips and derived it from their theorem in Lean (`earlier_lean_proof/Final.lean`). |
| When was the Lean version finished? | Not established here. It was present on 26 December 2026. |

So the Big-3 conjecture is **proved for every n ≥ 4 by that project**, and this repository does **not** claim the first proof. The same project also announced cycles for n = 9 ([13560](https://github.com/the-omega-institute/trureturing/pull/13560)) and n = 10 ([13580](https://github.com/the-omega-institute/trureturing/pull/13580)); only the titles of those two were seen.

**How the two proofs compare.**

| | the earlier proof | the proof here |
|---|---|---|
| Building blocks | circles of alternating n and n − 1 flips, joined along rings of alternating n − 1 and n − 2 flips, plus a second kind of ring that also uses the n flip | the same circles (bracelets) and the same first kind of ring (gluing cycles), nothing else |
| Which rings are used | chosen by induction on the number of labels handled, tracking many conditions on paths and cut edges | one short test on the bottom value and the first value after n |
| What it gives | that a cycle exists, from a recursive construction | an explicit rule for the next flip, which lists all n! stacks while storing only the current stack and whose turn it is |
| Length | about 26,000 lines of Lean, including supporting files | about two pages |
| Checked by | Lean, rebuilt here | Lean, by a separate proof of our own (`../lean`, about 1,700 lines); checked by the author; no independent referee |

No explicit next-flip rule was found in the parts of that repository that were read. That is what may be new here, and a specialist should confirm it.

**A. Luo's 2026 REU report** ([pdf](https://math.indiana.edu/undergraduate/reu-summer-research-program/past-reu/2026/2026projects/austin-luo.pdf)) does not overlap with the rule. It was read through a text-extraction tool, not directly. It starts from the cycles alternating flips n and n − 2 and switches 8-cycles (B A B C)², where this proof starts from flips n and n − 1 and switches rings of length 2(n − 1). It gives no rule for choosing switches and no proof for all n. It proves that a quotient graph is Hamiltonian when n is a multiple of 4, and reports computations supporting its conjecture for n ≤ 9.

## 6. A side point: the diameter for n = 8

A fresh breadth-first search gives diameter 21 for flips (8, 7, 6) and 20 for (8, 6, 5), confirming the 21 in the report. Table 2 of Sawada and Williams (2016) also gives 21. The published table in arXiv 2511.16959 appears to list 16 for (8, 7, 6), which would contradict its own smallest value of 20 for n = 8. We read that table only through text-extraction tools, so check the PDF before calling it a misprint.

## 7. Repeating the Lean rebuild

`earlier_lean_proof/` holds only our own two files. Copy them into an empty folder with a `lean-toolchain` file containing `leanprover/lean4:v4.35.0`, add the `D5` folder of `the-omega-institute/trureturing` at commit `8f4fbd5b7`, and run `lake exe cache get` and then `lake build`. The last line of output should list the three axioms above for `big3`.
