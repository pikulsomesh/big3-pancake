# Research notes: a structural route to the Big-3 conjecture

> **Update, 26 December 2026.** These notes predate `explicit_rule/PROOF.md`, which gives an explicit rule and a written proof for every n ≥ 5 (machine-checked in Lean, see `explicit_rule/lean`; checked by the author, not independently peer reviewed).

All terms are defined before use. Flips are written by their length: **A** reverses the top n pancakes (the whole stack), **B** the top n−1, **C** the top n−2. A stack is read top to bottom as a sequence p₁ … pₙ of the values 1 … n.

## 1. Two families of short cycles

**Bracelet cycles.** Applying A and B alternately, A B A B …, cycles back after 2n flips, because AB rotates the whole stack by one place. The 2n stacks on this cycle are exactly the 2n ways to read one circular arrangement of 1 … n (any starting point, either direction). A circular arrangement up to rotation and reflection is called a **bracelet**. So these cycles are in one-to-one correspondence with bracelets, and there are (n−1)!/2 of them. They cover every stack exactly once.

**Gluing cycles.** Applying B and C alternately cycles back after 2(n−1) flips, because BC rotates the top n−1 pancakes. B and C never move the bottom pancake. Let x be the bottom value and let K be the bracelet formed by the other n−1 values. On this cycle, x visits each of the n−1 gaps of K exactly once. We call this the **gluing cycle Γ(x, K)**. There are n·(n−2)!/2 of them, and they also cover every stack exactly once. In particular, **two different gluing cycles never share a stack.**

## 2. The construction

1. Start with all bracelet cycles. Every stack has two bracelet-cycle edges (A and B). The C edges form a perfect matching: every stack has exactly one.
2. To **switch on** a gluing cycle Γ(x, K), remove its n−1 B-edges and add its n−1 C-edges. Every stack still has exactly two chosen edges, so the result is again a set of disjoint cycles covering all stacks.
3. The n−1 B-edges of Γ(x, K) lie in n−1 *different* bracelets: insert x into each gap of K. (For n ≥ 5, K has at least 4 distinct values, so no rotation or reflection maps K to itself.)

Because gluing cycles never share a stack, **the final result depends only on the set S of gluing cycles that are switched on, not on the order.** So the question becomes:

> **Problem.** Find a set S of pairs (x, K) such that switching on exactly the gluing cycles in S turns the bracelet cycles into a single Hamilton cycle.

A set S is also a **successor rule** in the Sawada–Williams sense. At a stack with bottom value x, whose top n−1 values form bracelet K, the next flip is decided by whether (x, K) ∈ S and by which flip was used last. If membership in S can be decided by a simple test on (x, K), this gives an explicit, constant-memory listing of all n! stacks.

## 3. Computational evidence

A randomized greedy search (switch on a gluing cycle whenever it reduces the number of cycles, evaluated exactly with treaps) finds such a set S for **every n from 5 to 11**. Each resulting Hamilton cycle was checked independently (`verify.py`).

It still works when **every** gluing cycle Γ(n, K) (largest value at the bottom) is forced into S first: n = 5, 6, 7, 8, 9 all succeed.

**Restricted pool.** The search also succeeds when it may only use gluing cycles Γ(x, K) such that either x = n, or n and n−1 are adjacent in the circle K (`PRED=1` in `hamsearch.c`). This works for every n from 5 to 10. It suggests a two-level structure: the gluing cycles that move n, plus gluing cycles in which n−1 and n travel together as a two-sided domino. That is effectively a problem with n−1 units, which is the shape an induction needs.

> **Conjecture (restricted pool).** For every n ≥ 5 there is a Hamilton cycle of this form using only gluing cycles Γ(x, K) with x = n, or with n and n−1 adjacent in K.

Two natural fully recursive versions were tested and fail. Requiring the values larger than x to form a contiguous block in increasing order around the circle fails from n = 7. Requiring that block to rise to n and then fall works for n = 5–7 but not for n = 8 or 9 (12 random seeds each). Requiring only a contiguous block, in any order, works up to n = 8 and fails at n = 9 (5 seeds).

## 4. A reduction from n to n−1, and its obstruction

Switching on all Γ(n, K) merges the bracelets into **groups**. Each group is indexed by the bracelet of 1 … n−1 obtained by deleting n. So the groups correspond one-to-one with bracelets for n−1.

A gluing cycle Γ(x, D) with x < n (so D contains n) touches the groups obtained by inserting x into each gap of D with n deleted. That is exactly the set of bracelets touched by the gluing cycle Γ(x, D∖n) one level down. So the level-n problem on groups looks like the level-(n−1) problem.

**Obstruction.** The two gaps of D next to n map to the *same* group, so each lifted gluing cycle touches one group twice. Computationally, at n = 5 every lifted gluing cycle splits that doubled group instead of merging cleanly. Lifting the level-4 solution therefore leaves 2 cycles, and two lifts of the same lower gluing cycle never fix it. The working solutions instead combine lifts of *different* lower gluing cycles. A proof by induction needs a rule saying which lifts to pair.

**Counting constraint.** A switch whose n−1 edges lie in n−1 different current cycles merges them into one, reducing the cycle count by n−2. Since (n−1)!/2 is divisible by n−2 for n ≥ 5, reaching exactly one cycle is impossible using only such clean merges. At least one switch must touch some cycle twice and still merge. So every Hamilton cycle of this form uses at least one such "doubled" switch, and any explicit construction has to handle them.

## 6. The carrier reformulation

Follow a walk through the bracelet cycles. Inside a bracelet you move from bead to bead around the circle (the *bead* of value z is the B-edge joining the two readings with z at the bottom). At the bead of value z, if Γ(z, K) is switched off you pass straight through; if it is switched on, z jumps over the next value ahead and you continue in the new bracelet.

Record the walker's state as a sequence s = s₁ s₂ … sₙ: s₁ is the current value and the rest is the circle read in the direction of travel. The walk becomes this map on all n! sequences:

```
T(s) = s₂ s₃ … sₙ s₁     if (s₁, bracelet of s₂…sₙ) is not in S   (rotate)
T(s) = s₃ … sₙ s₂ s₁     if it is in S                             (swap s₁ and s₂, then rotate twice)
```

T is a bijection: its inverse reads the last value and the bracelet of the rest, which is the same pair. Each cycle of the graph gives two cycles of T, one per direction of travel.

> **Reformulation.** Switching on S gives a Hamilton cycle if and only if T has exactly two cycles.

Checked computationally for n = 5 to 8 (`scripts/tmodel.py`): in all 16 tests (found solutions and random sets S) the number of T-cycles is exactly twice the number of graph cycles. A formal write-up of the argument is still to be done.

T uses only "rotate" or "swap the first two, then rotate twice". This is close to the sigma-tau problem (rotate, or swap the first two), which Sawada and Williams solved with an explicit successor rule; their methods are the natural tool here. One extra condition: membership in S must not change when s₂…sₙ is reversed.

> **Conjecture (successor rule).** There is a simple explicit set S, invariant under reversing s₂…sₙ, for which T has exactly two cycles for every n ≥ 5. This would prove the Big-3 conjecture.

## 7. Next steps

- Write up the carrier reformulation as a formal lemma.
- Find an explicit rule for S using sigma-tau successor-rule ideas, testing candidates on T
- (earlier idea) Find an explicit rule for S (for example by fixing a canonical position of n and testing on n = 5 … 11), then prove the doubled switches merge.
- Use the cyclic relabelling symmetry (values v ↦ v+1 mod n) and the factor group lemma: a Hamilton cycle in the quotient graph whose net relabelling generates the cyclic group lifts to a Hamilton cycle. This shrinks the search by a factor of n.
- Formalize the reduction in Lean once a rule is found. (Done: `explicit_rule/lean`.)

## 8. Symmetric cycles and n = 12

**Method.** Let g be a relabelling of the values, of order h. Relabelling commutes with flips and moves every stack, so the stacks fall into n!/h orbits. If a flip word w is a Hamilton cycle on the orbits, and its net effect on a stack is a relabelling that generates ⟨g⟩, then w repeated h times is a Hamilton cycle of the whole network (the factor group lemma). `symsearch.c` runs the gluing search of section 3 on the orbits.

**A parity obstruction.** For even n ≥ 6, no gluing set S that is invariant under the shift v ↦ v+1 (mod n) gives a Hamilton cycle.

*Proof.* Let H be such a cycle. The shift g maps H to itself and fixes no stack. Its order n is at least 3, so it acts on H as a rotation. Hence H is a word w of length (n−1)! repeated n times, and the net effect of w is a generator of ⟨g⟩, which for even n is an odd permutation. Every second flip of w is A, so w has (n−1)!/2 flips A and (n−1)!/2 flips B or C. For even n, B and C have the same sign, so the sign of w is a product of two (n−1)!/2-th powers of ±1. Since (n−1)!/2 is even, w is an even permutation, a contradiction. ∎

So the shift by 1 cannot be used at n = 12. The search uses a relabelling with cycles of lengths 5 and 7 instead. It is an even permutation of order 35, and leaves 12!/35 = 13,685,760 orbits.

**Results.** Each word below was expanded and checked on all n! stacks.

| n | cycle lengths of g | order h | orbits |
|---|---|---|---|
| 6 | 5, 1 | 5 | 144 |
| 7 | 7 | 7 | 720 |
| 8 | 3, 5 | 15 | 2,688 |
| 9 | 9 | 9 | 40,320 |
| 9 | 3, 5, 1 | 15 | 24,192 |
| 10 | 7, 3 | 21 | 172,800 |
| 11 | 11 | 11 | 3,628,800 |
| 11 | 7, 3, 1 | 21 | 1,900,800 |
| **12** | **5, 7** | **35** | **13,685,760** |

So shift-invariant sets S exist for n = 7, 9 and 11. For n = 5 there is none: `scripts/shift_invariant.py` tries all of them.

The n = 12 word is `cycles/big3_n12_sym35.txt.xz` (first line "12 35", second line w). It took 124 seconds to find:

```
gcc -O3 -march=native -o symsearch symsearch.c
./symsearch 5,7 2 40 w12.txt
g++ -O2 -fopenmp -o verify_lift verify_lift.cpp
xz -dc cycles/big3_n12_sym35.txt.xz | ./verify_lift
```
