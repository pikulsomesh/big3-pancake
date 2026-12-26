# Research notes: a structural route to the Big-3 conjecture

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

## 5. Next steps

- Find an explicit rule for S (for example by fixing a canonical position of n and testing on n = 5 … 11), then prove the doubled switches merge.
- Use the cyclic relabelling symmetry (values v ↦ v+1 mod n) and the factor group lemma: a Hamilton cycle in the quotient graph whose net relabelling generates the cyclic group lifts to a Hamilton cycle. This shrinks the search by a factor of n.
- Formalize the reduction in Lean once a rule is found.
