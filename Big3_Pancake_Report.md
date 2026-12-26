# The Big-3 Pancake Conjecture: Work Log and Results

**Somesh Mohapatra, with Claude (Anthropic)**
**Dates:** 26 December 2026 (overnight session and morning follow-up)
**Repository:** https://github.com/pikulsomesh/big3-pancake (public)

---

## 1. Summary

> **Correction, 26 December 2026 (later the same day).** This report predates two things. First, `explicit_rule/PROOF.md` now gives an explicit rule and a written proof for every n ≥ 5. Second, other authors had already announced results beyond n = 8 during 2026, including a claim for every n ≥ 4, so the statements below that n = 9 to 11 were not previously known should not be relied on. See section 5 of `explicit_rule/review/REVIEW.md`.

- **Problem.** The Big-3 conjecture of Sawada and Williams (2016) asks whether the *Big-3 pancake network* has a Hamilton cycle for every n ≥ 4. Before this work, Hamilton cycles were known only for n = 4 to 8 (arXiv 2511.16959, published in DMTCS 2026).
- **New computational results.** We found and independently verified Hamilton cycles for **n = 9, 10 and 11**. The largest has 39,916,800 vertices. As far as we can tell, these cases were not previously known.
- **A structural method.** Every cycle from n = 5 to 11 can be built from one family of "gluing" moves on circular arrangements (bracelets). Because these moves never overlap, a Hamilton cycle is described by a *set* of gluings, which is exactly the successor-rule format used by Sawada and Williams.
- **A clean reformulation (new this morning).** The problem is equivalent to choosing a set S so that a simple "rotate, or rotate-and-swap" map on sequences has exactly two cycles. This was confirmed computationally for n = 5 to 8.
- **Two conjectures** that would imply the full result, and a precise description of the obstruction a proof must get past.
- **Status.** The conjecture is **not yet proved** for all n. Everything below is either computed and verified, or clearly marked as a conjecture.

---

## 2. The problem

**Stack and flips.** A stack of n pancakes of distinct sizes is a sequence p₁ p₂ … pₙ of the values 1 … n, read from top to bottom. A *prefix reversal* (a "flip") of length k reverses the top k pancakes.

**Big-3 flips.** We use only the three longest flips:

- **A**: reverse the top n (the whole stack)
- **B**: reverse the top n − 1
- **C**: reverse the top n − 2

**Big-3 pancake network.** This graph has one vertex for each of the n! stacks. Two stacks are joined by an edge when one Big-3 flip turns one into the other. Every vertex has exactly 3 neighbours (the graph is *cubic*). The three flips generate all n! stacks for n ≥ 4 (Bass and Sudborough, 2003), so the graph is connected. It is a *Cayley graph* of the symmetric group.

**Hamilton cycle.** A Hamilton cycle is a closed walk that visits every vertex exactly once. Equivalently, it is a *cyclic Gray code*: a listing of all n! stacks in which each stack comes from the previous one by a single Big-3 flip, and the last stack returns to the first.

**Conjecture (Sawada and Williams 2016).** For every n ≥ 4, the Big-3 pancake network has a Hamilton cycle.

It is a special case of the Lovász conjecture that every connected Cayley graph has a Hamilton cycle. The same paper also conjectures that sorting with Big-3 flips (plain and burnt) can be done in polynomial time. We did not work on that question.

**Prior status.** A November 2025 paper (arXiv 2511.16959, DMTCS vol. 28, Permutation Patterns 2025) reports Hamilton cycles for n = 4 to 8, and does not claim more.

---

## 3. Basic facts we checked

Computed by breadth-first search for small n. "Diameter" is the largest distance between two stacks. "Girth" is the length of the shortest cycle.

| n | vertices | connected | diameter | girth |
|---|---|---|---|---|
| 4 | 24 | yes | 4 | 6 |
| 5 | 120 | yes | 8 | 8 |
| 6 | 720 | yes | 12 | 8 |
| 7 | 5,040 | yes | 15 | 8 |
| 8 | 40,320 | yes | 21 | 8 |

The n = 7 values match the published paper. Our n = 8 diameter (21) should be cross-checked against the paper's table: an automated summary of the paper suggested 16, but we did not read the table directly.

For n ≥ 5, the only cycles of length 8 come from the word (A B C B)², repeated in its rotations and reversals.

---

## 4. Method 1: general cycle merging (first approach)

**Idea.** Start with a *2-factor*: a set of disjoint cycles that together cover every vertex. Then repeatedly merge cycles until only one remains.

1. **Starting 2-factor.** Alternating B and C rotates the top n − 1 pancakes, so B C B C … closes after 2(n − 1) flips. These cycles cover every vertex. The leftover A-edges form a *perfect matching* (every vertex has exactly one).
2. **Merging move.** Choose a closed walk that alternates between a 2-factor edge and a matching edge (an *alternating cycle*). Swapping which of its edges belong to the 2-factor gives a new 2-factor. Candidate walks were taken from all closed words ("relators") up to length 2n + 2. The basic one is (A B)ⁿ, which is the identity because AB rotates the whole stack.
3. **Exact evaluation.** Each current cycle is stored as an *implicit treap* (a balanced binary search tree ordered by position along the cycle, with lazy reversal). This gives a vertex's position along its cycle in O(log n!) time, so the number of cycles a swap would produce can be computed exactly. It works even when the swap touches the same cycle several times, which a simple union-find check cannot handle. This is the same idea used by the LKH route-optimisation solver.
4. **Search.** Try vertices in random order and accept a swap if it strictly reduces the number of cycles. If the search gets stuck, restart with a new random seed.

**Results.** Hamilton cycles for n = 5, 7, 8 at the first seed, and n = 6 and **n = 9** (seed 6) after restarts. For n = 10 this method got stuck at a few hundred cycles. A plain union-find greedy (with no exact evaluation) got stuck much earlier, for example 808 cycles at n = 8.

---

## 5. Method 2: bracelets and gluing cycles (the method that scales)

### 5.1 Bracelet cycles

Alternating A and B (A B A B …) closes after 2n flips, because AB rotates the whole stack by one place. The 2n stacks on such a cycle are the 2n ways of reading one circular arrangement of 1 … n: any starting point, either direction.

A circular arrangement up to rotation and reflection is called a **bracelet**. So these cycles correspond one-to-one with bracelets. There are (n − 1)!/2 of them, and they cover every stack exactly once.

**Bead picture.** Inside a bracelet cycle, the B-edge joins the two readings that have the same bottom value x. Call it the *bead* of x. Going around the bracelet cycle visits the beads in the circular order of the arrangement, joined by A-edges.

### 5.2 Gluing cycles

Alternating B and C closes after 2(n − 1) flips. B and C never move the bottom pancake. Let x be the bottom value and let K be the bracelet formed by the other n − 1 values. Along this cycle, x passes through each of the n − 1 gaps of K exactly once, because C moves x across one neighbour. We call it the **gluing cycle Γ(x, K)**.

- There are n · (n − 2)!/2 gluing cycles, and they also cover every stack exactly once. In particular, **two different gluing cycles never share a stack.**
- Γ(x, K) uses one B-edge (one bead) from each of the n − 1 bracelets obtained by inserting x into a gap of K. For n ≥ 5 these bracelets are all different: K has at least 4 distinct values, so no rotation or reflection maps it to itself.

### 5.3 Switching gluing cycles on

Start from all bracelet cycles. The C-edges form a perfect matching. To **switch on** Γ(x, K), remove its n − 1 B-edges and add its n − 1 C-edges. Every stack still has exactly two chosen edges, so the result is again a set of disjoint cycles covering all stacks.

Because gluing cycles never share a stack, **the result depends only on the set S of gluing cycles switched on, not on the order.**

> **Problem (reformulated).** Find a set S of pairs (x, K) such that switching on exactly the gluing cycles in S turns the bracelet cycles into one Hamilton cycle.

Such a set is a **successor rule**: from any stack, the next flip is decided by the bottom value x, the bracelet K of the other values, and the previous flip. If membership in S is a simple test, this lists all n! stacks using constant memory.

### 5.4 Results

The same treap search, restricted to gluing cycles only (the words (B C)ⁿ⁻¹ and (C B)ⁿ⁻¹) and started from bracelet cycles:

| n | vertices | bracelets (start cycles) | result | seed | search time |
|---|---|---|---|---|---|
| 5 | 120 | 12 | Hamilton cycle | 1 | < 1 s |
| 6 | 720 | 60 | Hamilton cycle | 1 | < 1 s |
| 7 | 5,040 | 360 | Hamilton cycle | 2 | < 1 s |
| 8 | 40,320 | 2,520 | Hamilton cycle | 1 | < 1 s |
| 9 | 362,880 | 20,160 | Hamilton cycle | 2 | ~10 s |
| **10** | **3,628,800** | **181,440** | **Hamilton cycle** | **1** | **38 s** |
| **11** | **39,916,800** | **1,814,400** | **Hamilton cycle** | **1** | **761 s** |

n = 10 and n = 11 each closed in a single pass.

---

## 6. Verification

Each cycle is stored as one line of digits: 0, 1, 2 mean flips A, B, C. Starting from the sorted stack and applying the digits in order must visit every stack exactly once and return to the sorted stack.

Two independent checkers were written, separately from the search code:

- `verify.py` (Python, stores every visited stack in a set)
- `verify_fast.c` (C, a bitmap indexed by permutation rank; for large n)

| n | steps | distinct stacks | n! | closes | verdict |
|---|---|---|---|---|---|
| 4 | 24 | 24 | 24 | yes | VALID |
| 5 | 120 | 120 | 120 | yes | VALID |
| 6 | 720 | 720 | 720 | yes | VALID |
| 7 | 5,040 | 5,040 | 5,040 | yes | VALID |
| 8 | 40,320 | 40,320 | 40,320 | yes | VALID |
| 9 | 362,880 | 362,880 | 362,880 | yes | VALID (both checkers) |
| 10 | 3,628,800 | 3,628,800 | 3,628,800 | yes | VALID (both checkers) |
| 11 | 39,916,800 | 39,916,800 | 39,916,800 | yes | VALID (C checker, raw and compressed file) |

**Caveat.** Both checkers were written by the same author as the search code. Before submitting a paper, ask someone else to write a third checker from scratch. The test is short: about 20 lines.

---

## 7. Structural findings toward a proof

### 7.1 A counting obstruction (proved)

Suppose a switch's n − 1 B-edges lie in n − 1 *different* current cycles. Then it merges them all into one and lowers the cycle count by exactly n − 2. Call this a **clean merge**.

We start with (n − 1)!/2 cycles. For n ≥ 5 this number is divisible by n − 2, since (n − 1)!/2 = (n − 2) · (n − 1)(n − 3)!/2. Reaching exactly one cycle means lowering the count by (n − 1)!/2 − 1, which leaves remainder −1 modulo n − 2.

> **Consequence.** Clean merges alone can never give a Hamilton cycle. Every Hamilton cycle of this form must use at least one switch that touches the same current cycle twice and still reduces the count.

The same divisibility argument rules out the "dual" version, where gluing cycles are the starting 2-factor and bracelets are the switches.

### 7.2 Reduction from n to n − 1, and where it breaks

Switching on **every** Γ(n, K) (largest value at the bottom) is always allowed. The search still closes the cycle afterwards for n = 5 to 9.

These switches are clean and disjoint. They merge the bracelets into **groups**. Each group is labelled by the bracelet of 1 … n − 1 you get by deleting n, so the groups correspond one-to-one with bracelets one size down.

A gluing cycle Γ(x, D) with x < n touches exactly the groups that the lower gluing cycle Γ(x, D with n deleted) touches one level down. So the level-n problem on groups looks like the level-(n − 1) problem.

**The obstruction.** The two gaps next to n map to the same group, so every lifted gluing cycle touches one group twice. Computationally, at n = 5, every such lift **splits** that group rather than merging it. So lifting the n = 4 solution leaves 2 cycles. Two lifts of the same lower gluing cycle never fix this. The working solutions combine lifts of *different* lower gluing cycles. A proof by induction needs a rule for which lifts to pair.

### 7.3 Restricted candidate pools (search experiments)

We tried restricting which gluing cycles the search may use. Here Γ(x, K) is allowed only if the condition holds.

| Condition | Result |
|---|---|
| x = n, **or** n and n − 1 are adjacent in K | Works for **every n = 5 to 10** |
| Values larger than x form a contiguous block in K (any order) | Works n = 5–8; fails n = 9 (5 seeds) |
| That block rises to n then falls | Works n = 5–7; fails n = 8, 9 (12 seeds) |
| That block is in increasing order | Works n = 5, 6; fails from n = 7 |
| Single adjacency tests (for example x − 1 and x + 1 adjacent) | Fail already at n = 5 |
| Deterministic greedy order (no randomness) | Works n = 6, 7, 8; ends at 2 cycles for n = 5 and 9 |

> **Conjecture 1 (restricted pool).** For every n ≥ 5 there is a Hamilton cycle of the bracelet-gluing form that uses only gluing cycles Γ(x, K) with x = n, or with n and n − 1 adjacent in K.

This suggests a two-level structure. One level is the gluing cycles that move n. The other treats n − 1 and n as a single two-sided "domino", which is effectively a problem with n − 1 units.

### 7.4 The carrier reformulation (new, 26 Dec morning)

Follow a Hamilton walk through the bead picture. Inside a bracelet you move from bead to bead around the circle. At the bead of value z:

- If Γ(z, K) is switched off, you pass straight through.
- If it is switched on, z *jumps over the next value ahead*, landing in a different bracelet, and you continue from there.

Record the walker's state as the sequence s = s₁ s₂ … sₙ, where s₁ is the current value and the rest are the circle read in the direction of travel. The walk becomes the following map on all n! sequences:

```
T(s) = s₂ s₃ … sₙ s₁        if (s₁, bracelet of s₂…sₙ) is NOT in S   (rotate)
T(s) = s₃ … sₙ s₂ s₁        if (s₁, bracelet of s₂…sₙ) IS in S       (swap s₁,s₂, then rotate twice)
```

T is a bijection. Its inverse reads the last value z and the bracelet of the rest, which is the same pair (z, K). Each cycle of the graph gives two cycles of T, one for each direction of travel.

> **Theorem (reformulation).** Switching on S gives a Hamilton cycle of the Big-3 network **if and only if** T has exactly two cycles.

**Computational check.** For n = 5 to 8 we computed both counts, for the found solutions and for random sets S. The number of T-cycles was always exactly twice the number of graph cycles. For example, n = 8 with a random S gave 123 graph cycles and 246 T-cycles. Found solutions gave 1 graph cycle and 2 T-cycles, each of length n!/2.

**Why this matters.** T uses only two moves: rotate (σ), or swap the first two then rotate twice (τ followed by σ²). That is very close to the **sigma-tau problem** (moves: rotate, or swap the first two), which Sawada and Williams solved in 2018–2020 with an explicit successor rule. Their techniques are the natural tool for an explicit rule for S here.

One extra condition applies: membership in S must not change when s₂…sₙ is reversed, because K is unoriented.

> **Conjecture 2 (successor rule).** There is a simple, explicitly described set S, invariant under reversing s₂…sₙ, for which T has exactly two cycles for every n ≥ 5.

Conjecture 2 implies the Big-3 conjecture.

---

## 8. What did not work (for the record)

- **Plain greedy merging with union-find** (accepting only switches whose edges lie in distinct cycles): stuck far from one cycle (for example 808 cycles at n = 8).
- **Naive induction**: switch on all Γ(n, ·), then lift each lower-level gluing cycle once. Fails at n = 5 (2 cycles) for every choice of lift, and for every pair of lifts of the same lower cycle.
- **Simple adjacency rules** for S ("select Γ(x, K) if values u, v are adjacent in K" for u, v drawn from x ± 1, x ± 2, 1, 2, n, n − 1, with or without conditions on x): none gives one cycle even at n = 5.
- **General relators for n = 10** (Method 1): stuck at about 800–900 cycles after one pass. Method 2 solved n = 10 in 38 seconds.

---

## 9. Repository contents

| File | What it is |
|---|---|
| `README.md` | Problem statement, results table, how to run |
| `NOTES.md` | Structural notes (sections 5 and 7 of this report, in short form) |
| `hamsearch.c` | Search program (treap-based exact merging; options below) |
| `genwords.py` | Generates relator words for Method 1 |
| `gamma_N.txt` | Gluing-cycle words (B C)ⁿ⁻¹ and (C B)ⁿ⁻¹ for Method 2 |
| `verify.py` | Independent Python checker (accepts `.xz` files) |
| `verify_fast.c` | Independent C checker for large n |
| `cycles/big3_nN.txt[.xz]` | Verified Hamilton cycles, n = 4 … 11 |

**hamsearch options** (environment variables): `INITM=2` starts from bracelet cycles (Method 2); `FORCEMAX=1` switches on all Γ(n, ·) first; `PRED=1|2|3|5` restricts the candidate pool (section 7.3); `ORDER=0|1` uses a deterministic order.

**Reproduce n = 10:**

```
gcc -O3 -march=native -o hamsearch hamsearch.c
INITM=2 ./hamsearch 10 gamma_10.txt 1 600 big3_n10.txt
gcc -O2 -o verify_fast verify_fast.c
./verify_fast 10 < big3_n10.txt
```

---

## 10. Next steps

1. **Prove the reformulation formally.** Write up the carrier argument of section 7.4 as a lemma, with full details on the directions of the readings.
2. **Find an explicit S** using sigma-tau successor-rule ideas. Test candidate rules quickly on T for n = 5 to 11; T is much cheaper to evaluate than the graph.
3. **Prove Conjecture 1 or 2** for all n. The step to control is the "doubled" switch of section 7.1.
4. **n = 12** (479 million vertices) needs more memory than this machine has. Use the cyclic relabelling symmetry (values v ↦ v + 1 mod n) with the factor group lemma: a Hamilton cycle in the quotient graph whose net relabelling generates the cyclic group lifts to a Hamilton cycle. This shrinks the search by a factor of 12.
5. **Formalize in Lean** once a rule is found, and verify the small cases there too.
6. **Contact Joe Sawada** with the n = 9–11 results and the repository.
7. **Third-party verification** of the cycle files before submitting to arXiv or a journal.

---

## 11. References

- J. Sawada and A. Williams, "Successor rules for flipping pancakes and burnt pancakes", *Theoretical Computer Science* 609 (2016) 60–75. (Source of the Big-3 conjectures.)
- "Generating the symmetric group by three prefix reversals", arXiv 2511.16959; *Discrete Mathematics & Theoretical Computer Science* 28:1 (Permutation Patterns 2025), 2026. (Hamilton cycles for n = 4–8; girth and diameter data.)
- "The girths of the cubic Pancake graphs", arXiv 2201.05733.
- J. Sawada and A. Williams, "Greedy flipping of pancakes and burnt pancakes", *Discrete Applied Mathematics* 210 (2016) 61–74.
- J. Sawada and A. Williams, "Solving the sigma-tau problem", *ACM Transactions on Algorithms* (2020). (Closest known analogue of the reformulation in section 7.4.)
- T. Mütze, "Combinatorial Gray codes — an updated survey", *Electronic Journal of Combinatorics* Dynamic Survey DS26 (2023).
- C. Bass and I. H. Sudborough, "Pancake problems with restricted prefix reversals and some corresponding Cayley networks", *Journal of Parallel and Distributed Computing* (2003).

---

## 12. Credit

Code, computations and analysis were developed by Somesh Mohapatra with the help of Claude (Anthropic), an AI assistant. Suggested acknowledgment wording: *"Computations and exploratory analysis were carried out with the assistance of Claude (Anthropic)."*

---

## Appendix A. Complete run log (every attempt, successful or not)

"Cycles" means the number of disjoint cycles left when the search stopped; 1 means a Hamilton cycle.

### A.1 Method 1, union-find greedy (Python prototype, `merge.py`)

Only accepts a swap if all its removed edges lie in different current cycles. Candidate words: relators up to length 2n + 2.

| n | start cycles | final cycles |
|---|---|---|
| 5 | 15 | 7 |
| 6 | 72 | 12 |
| 7 | 420 | 104 |
| 8 | 2,880 | 808 |

**Verdict:** does not work; motivated exact evaluation.

### A.2 Method 1, exact treap evaluation (`hamsearch.c`, start = B/C cycles)

| n | seed | final cycles |
|---|---|---|
| 5 | 1 | **1** |
| 6 | 1 | 3 |
| 6 | 2 | **1** |
| 6 | 3 | **1** |
| 6 | 4 | 2 |
| 6 | 5 | **1** |
| 7 | 1 | **1** |
| 8 | 1 | **1** |
| 9 | 1 | 3 (10 s pass 1, no change in pass 2) |
| 9 | 2 | 4 |
| 9 | 3 | 2 |
| 9 | 4 | 2 |
| 9 | 5 | 4 |
| 9 | 6 | **1** (first n = 9 cycle) |
| 10 | 1 | 836 after pass 1 (166 s); process stopped |
| 10 | 2 | 884 after pass 1 (212 s); stopped once Method 2 succeeded |

Shortest alternating relators (needed for merging): length 2n for every n = 5 to 11, namely (A B)ⁿ, plus (A C)ⁿ for even n.

### A.3 Method 2, bracelets + gluing cycles only (`INITM=2`, words (B C)ⁿ⁻¹, (C B)ⁿ⁻¹)

| n | seed | final cycles |
|---|---|---|
| 5 | 1 | **1** |
| 6 | 1 | **1** |
| 7 | 1 | 2 |
| 7 | 2 | **1** |
| 8 | 1 | **1** |
| 9 | 1 | 2 |
| 9 | 2 | **1** |
| 10 | 1 | **1** (38 s, single pass) |
| 11 | 1 | **1** (761 s, single pass) |

### A.4 Deterministic orders (Method 2, no random shuffle)

| order | n=5 | n=6 | n=7 | n=8 | n=9 |
|---|---|---|---|---|---|
| rank order | 2 | **1** | **1** | **1** | 2 |
| reverse rank order | 2 | **1** | **1** | **1** | 2 |

### A.5 Forcing all Γ(n, ·) first (`FORCEMAX=1`)

| n | cycles after forcing | final | seed |
|---|---|---|---|
| 5 | 3 | **1** | 1 |
| 6 | 12 | **1** | 1 |
| 7 | 60 | **1** | 1 |
| 8 | 360 | **1** | 1 |
| 9 | 2,520 | **1** | 1 |

Extra gluing cycles needed after forcing (x < n): n = 5: 2; n = 6: 7 (lifts of 6 distinct lower gluing cycles, one used twice); n = 7: 32 (29 distinct lower gluing cycles, 3 used twice).

### A.6 Naive induction (all Γ(n, ·) plus lifted lower solution)

Lift rules tried (where to insert n into the lower bracelet): next to the minimum on its smaller-neighbour side; minimum, larger side; maximum, smaller side; maximum, larger side. Base: S₄ = {Γ(4, (1 2 3))}.

| rule | n=5 | n=6 | n=7 | n=8 |
|---|---|---|---|---|
| min-small | 2 | 6 | 20 | 88 |
| min-large | 2 | 4 | 14 | 64 |
| max-small | 2 | 4 | 14 | 64 |
| max-large | 2 | 4 | 12 | 60 |

Exhaustive at n = 5: each of the 12 possible single lifts gives 2 cycles; no pair or triple of lifts of the same lower gluing cycle gives 1.

**n = 4 exhaustive:** the 8 sets that work are any single gluing cycle, or any three of the four.

### A.7 Simple predicate rules for S (select all Γ(x, K) satisfying a test)

Tests: "u and v adjacent in K" (or not adjacent), u, v ∈ {x − 2, x − 1, x + 1, x + 2 (mod n), 1, 2, n, n − 1}, combined with x-conditions {all, x < n, x > 1, 1 < x < n, x even, x odd}. **None gives one cycle at n = 5**; the best leave 2 cycles.

### A.8 Restricted candidate pools (search may only use allowed gluing cycles)

| pool | n=5 | n=6 | n=7 | n=8 | n=9 | n=10 |
|---|---|---|---|---|---|---|
| PRED=1: x = n, or n and n−1 adjacent | **1** | **1** (seed 16; seeds 1–15 gave 2) | **1** | **1** | **1** | **1** (seed 1) |
| PRED=2: larger values contiguous | **1** | **1** | **1** | **1** | 6 (best of 5) | – |
| PRED=3: larger values contiguous, increasing | **1** | **1** | 2 | 6 | 23 | – |
| PRED=5: larger values contiguous, rise then fall | **1** | **1** | **1** | 3 (best of 12) | 6 (best of 12) | – |
| PRED=1 + FORCEMAX | **1** | **1** | **1** | **1** | **1** (seed 6) | not found (2 seeds) |

### A.9 Carrier reformulation check (`tmodel.py`)

| n | S | graph cycles | T cycles |
|---|---|---|---|
| 5 | found solution | 1 | 2 (each of length 60) |
| 5 | random (3 trials) | 3, 2, 3 | 6, 4, 6 |
| 6 | found solution | 1 | 2 (each 360) |
| 6 | random | 11, 11, 10 | 22, 22, 20 |
| 7 | found solution | 1 | 2 (each 2,520) |
| 7 | random | 32, 27, 27 | 64, 54, 54 |
| 8 | found solution | 1 | 2 (each 20,160) |
| 8 | random | 123, 143, 150 | 246, 286, 300 |

The T count is exactly twice the graph count in all 16 tests.

## Appendix B. Where everything is in the repository

- Root: `README.md`, `NOTES.md`, this report, `hamsearch.c` (search), `verify.py` and `verify_fast.c` (checkers), `genwords.py`, `gamma_5.txt` … `gamma_11.txt` (gluing words)
- `scripts/`: `merge.py` (A.1), `explore.py` (section 3), `altrel.py` (A.2 relators), `rule.py`, `rule2.py`, `rule3.py`, `lift2.py` (A.6), `predsearch.py` (A.7), `extract.py` (A.5), `tmodel.py` (A.9), `words_5.txt` … `words_10.txt` (Method 1 words)
- `cycles/`: `big3_nN.txt` for n = 4–9 (Method 1, plus n = 4 by exhaustive search), `big3_nN_bracelet.txt` for n = 5–9 (Method 2), `big3_n10.txt.xz` and `big3_n11.txt.xz` (Method 2)
- `logs/`: `run10.log`, `run11.log`
