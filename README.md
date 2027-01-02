# Big-3 pancake network: Hamilton cycles

This repository is a computational attack on the Big-3 conjecture of Sawada and Williams.

**Paper on sorting with all flips:** Somesh Mohapatra, "Pancake sorting with fewer than 4n/3 flips", preprint (2027, not refereed), [doi.org/10.5281/zenodo.25875757](https://doi.org/10.5281/zenodo.25875757). Its files and Lean proofs are in [`pancake-bounds`](pancake-bounds/README.md).

## The problem

Take a stack of n pancakes, all of different sizes. A *prefix reversal* (a "flip") of length k reverses the top k pancakes. The **Big-3 flips** are the three longest flips: lengths n, n−1 and n−2.

The **Big-3 pancake network** is the graph whose vertices are the n! orderings of the stack, with an edge between two orderings whenever one Big-3 flip turns one into the other. Every vertex has exactly 3 neighbours, so the graph is cubic. It is a Cayley graph of the symmetric group, because these three flips generate every ordering for n ≥ 4 (Bass and Sudborough, 2003).

A **Hamilton cycle** is a closed walk that visits every vertex exactly once. A **cyclic Gray code** is the same thing seen as a listing: an order of all n! stacks in which each stack follows from the previous one by one Big-3 flip, and the last returns to the first.

**Conjecture (Sawada and Williams, 2016).** For every n ≥ 4, the Big-3 pancake network has a Hamilton cycle (equivalently, a cyclic Gray code by Big-3 flips).

Source: J. Sawada and A. Williams, "Successor rules for flipping pancakes and burnt pancakes", *Theoretical Computer Science* 609 (2016) 60–75. The same paper also conjectures that sorting with Big-3 flips (plain and burnt) is solvable in polynomial time.

Prior computational status: a 2026 paper in *Discrete Mathematics & Theoretical Computer Science* ("Generating the symmetric group by three prefix reversals", Permutation Patterns 2025) reports Hamilton cycles for n = 4 to 8. Later in 2026 other authors announced results for n = 9, n = 10 and all n (see section 5 of the [review](explicit_rule/review/REVIEW.md)).

## Main result: an explicit rule for every n ≥ 5

[`explicit_rule/PROOF.md`](explicit_rule/PROOF.md) gives a simple successor rule and a written proof that it produces a Hamilton cycle for **every n ≥ 5**. With the known n = 4 cycle, this covers every case of the conjecture. The rule was walked in full for n = 5 to 13, and each step of the proof was checked by brute force for n = 5 to 9. **The proof is also machine-checked in Lean** ([`explicit_rule/lean`](explicit_rule/lean/README.md)), including n = 4. A second AI session reviewed it as well ([review](explicit_rule/review/REVIEW.md)). The author has checked the written proof; it has not had independent peer review.

**Earlier proof by others.** A [pull request of 6 October 2026](https://github.com/the-omega-institute/trureturing/pull/13759) in another project claims a different, recursive construction for every n ≥ 4, and that project now has a public Lean proof of the same statement. We rebuilt that Lean proof and it checks, so we do not claim the first proof. What may be new here is the explicit rule and the short proof. See section 5 of the review.

```
cd explicit_rule
gcc -O3 -march=native -o big3_rule big3_rule.c && ./big3_rule 10
python3 check_proof.py
```

`verify_rule.cpp` is a separate check of the rule, written from its statement in `PROOF.md` without reading the code in `explicit_rule/`. It records every stack visited, and confirms the rule for n = 5 to 13:

```
g++ -O2 -march=native -o verify_rule verify_rule.cpp && ./verify_rule 12
```

The sections below describe the earlier search work.

## Results so far

| n | vertices (n!) | Hamilton cycle | file |
|---|---|---|---|
| 4 | 24 | found | `cycles/big3_n4.txt` |
| 5 | 120 | found | `cycles/big3_n5.txt` |
| 6 | 720 | found | `cycles/big3_n6.txt` |
| 7 | 5,040 | found | `cycles/big3_n7.txt` |
| 8 | 40,320 | found | `cycles/big3_n8.txt` |
| **9** | **362,880** | **found (announced earlier by others)** | `cycles/big3_n9.txt` |
| **10** | **3,628,800** | **found (announced earlier by others)** | `cycles/big3_n10.txt.xz` |
| **11** | **39,916,800** | **found** | `cycles/big3_n11.txt.xz` |
| **12** | **479,001,600** | **found, as a word repeated 35 times (NOTES.md, section 8)** | `cycles/big3_n12_sym35.txt.xz` |

Each cycle file for n ≤ 11 is one line of digits. Digit 0, 1, 2 means flip the top n, n−1, n−2 pancakes. Starting from the sorted stack (0, 1, …, n−1) and applying the digits in order visits every ordering exactly once and returns to the sorted stack.

Check any file with an independent verifier (Python, or C for large n):

```
python3 verify.py 9 cycles/big3_n9.txt
python3 verify.py 10 cycles/big3_n10.txt.xz
gcc -O2 -o verify_fast verify_fast.c && xz -dc cycles/big3_n11.txt.xz | ./verify_fast 11
```

Structural checks from `explore`-style breadth-first search: the network is connected; diameter 4, 8, 12, 15, 21 for n = 4, 5, 6, 7, 8; girth (shortest cycle) 6 for n = 4 and 8 for n = 5 to 8.

## Method

1. **Start from a 2-factor.** Flipping the top n−1 and then the top n−2 pancakes rotates the top n−1 pancakes by one place. So alternating only those two flips walks around a cycle of length 2(n−1). These cycles cover every vertex exactly once (a *2-factor*: every vertex has exactly two cycle edges). There are n!/(2(n−1)) of them. The remaining edges (the full flips) form a perfect matching.
2. **Merge cycles by alternating-cycle switches.** Pick a closed walk in the graph that alternates between a 2-factor edge and a matching edge (for example the word (n, n−1) repeated n times, which is the identity because two flips of lengths n and n−1 rotate the whole stack). Swapping which of its edges are in the 2-factor gives a new 2-factor. Because the network has girth 8, there are no 4-cycle swaps, which is the usual simplest gluing tool; we use all relators (closed words) up to length 2n+2.
3. **Exact evaluation.** Each cycle of the current 2-factor is stored as an implicit treap (a balanced binary search tree keyed by position, with lazy reversal). This gives each vertex's position along its cycle in O(log n!) time, so we can compute exactly how many cycles a switch produces, even when it touches the same cycle several times. A switch is accepted if it strictly reduces the number of cycles. Moves are tried greedily in random vertex order, restarting with a new seed when stuck.

Code: `hamsearch.c` (search), `genwords.py` (relator words), `verify.py` (independent check).

```
gcc -O3 -march=native -o hamsearch hamsearch.c
python3 genwords.py 9 20 > words_9.txt
./hamsearch 9 words_9.txt 6 600 cycles/big3_n9.txt   # seed 6 succeeds
```

## Structural approach (see NOTES.md)

The n = 10 and n = 11 cycles were built only from one kind of gluing: start from the cycles given by bracelets (circular arrangements up to rotation and reflection) and switch on gluing cycles that alternate the n−1 and n−2 flips. These gluing cycles never share a stack, so a Hamilton cycle of this form is fully described by *which* gluing cycles are switched on. That makes it a successor-rule problem, the format Sawada and Williams use. Run it with:

```
INITM=2 ./hamsearch 10 gamma_10.txt 1 600 out.txt   # gamma_n.txt holds the words (1 2)^(n-1) and (2 1)^(n-1)
```

`NOTES.md` sets out the reduction from n to n−1 and the obstruction that a proof by induction must get past.

## Next steps

- Independent peer review of `explicit_rule/PROOF.md`.
- The conjecture on sorting with Big-3 flips in polynomial time is untouched.

## Full report and all experiments

- `Big3_Pancake_Report.md` is the complete write-up: methods, results, verification, structural findings, conjectures, the approaches that failed, and a run-by-run log of every experiment (Appendix A).
- `scripts/` holds the analysis and experiment scripts (see `scripts/README.md`).
- `logs/` has the n = 10 and n = 11 search logs.
- `cycles/big3_nN_bracelet.txt` (n = 5–9) are cycles built with the bracelet-gluing method; `cycles/big3_nN.txt` (n = 4–9) come from the general merging method.

## Credit

Code and computations were developed by Somesh Mohapatra with the help of Claude (Anthropic), an AI assistant.

## Related: a case of the Lovász conjecture

The main results below are collected in a paper by Somesh Mohapatra, "Special cases of Lovász's conjecture on Hamilton cycles", preprint (2027), [doi.org/10.5281/zenodo.25877157](https://doi.org/10.5281/zenodo.25877157). Its files are in [`lovasz/paper`](lovasz/paper/README.md). The author has reviewed that paper. It has not been refereed, and no independent expert has checked it or the single pages listed here.

[`lovasz/PROOF.md`](lovasz/PROOF.md) has a written proof, not reviewed by an independent expert, that the Cayley graph of any finite group generated by three involutions a, b, c with (ab)³ = 1 has a Hamilton path. [`lovasz/CYCLES.md`](lovasz/CYCLES.md) extends this to a Hamilton cycle in many of the remaining cases. [`lovasz/HARD_CASE.md`](lovasz/HARD_CASE.md) proves a Hamilton cycle whenever also (abac)² = 1, that is, for the symmetry groups of regular triangulations with these generators; this one is fully checked in Lean ([`lovasz/lean`](lovasz/lean/README.md)), with a shorter proof in [`lovasz/SHORT_PROOF.md`](lovasz/SHORT_PROOF.md). [`lovasz/RANDOM_WALKS.md`](lovasz/RANDOM_WALKS.md) uses random walks to prove one for an explicit family of matrix groups modulo primes, with a sparse set of possible exceptions. [`lovasz/UNIFORM.md`](lovasz/UNIFORM.md) extends this to all primes with sparse exceptions, and to families where one of |bc|, |ac| is small. [`lovasz/SMALL_ORDERS.md`](lovasz/SMALL_ORDERS.md) covers matrix groups where both orders stay fixed (one at least 7, the other at least 16) and the prime is large. [`lovasz/GIRTH6.md`](lovasz/GIRTH6.md) has a written proof, checked by a second AI session but by no independent expert, of a Hamilton path in every connected cubic vertex-transitive graph of girth 6. It also gives a Hamilton cycle when every vertex is on exactly one 6-cycle and the graph is not bipartite. [`lovasz/ZIGZAG.md`](lovasz/ZIGZAG.md) proves a Hamilton cycle in a case left open by Glover and Marušič, for groups generated by one involution a and an element x with (ax)³ = 1; this one is also fully checked in Lean. [`lovasz/CONJUGATION.md`](lovasz/CONJUGATION.md) proves a Hamilton cycle for every connected Cayley graph of a finite group with at least three elements whose connection set is closed under conjugation, fully checked in Lean; [`lovasz/NORMAL_CAYLEY.md`](lovasz/NORMAL_CAYLEY.md) has related results on digraphs. [`lovasz/SHIFTS.md`](lovasz/SHIFTS.md) extends this beyond Cayley graphs: every finite graph on at least three vertices has a Hamilton cycle if its shifts, the automorphisms that move every vertex to a neighbour, generate a transitive group; also fully checked in Lean. If the symmetries may also fix vertices, the question is open in general. [`lovasz/SHIFTS_GROUPS.md`](lovasz/SHIFTS_GROUPS.md) settles it for general linear groups with reflections, special linear groups with transvections and alternating groups with products of two disjoint transpositions, acting on any set, and, with published theorems assumed, for single conjugacy classes of SL(n, q) over large fields and of alternating groups that move many points, all in Lean. [`lovasz/SHIFTS_REFLECTIONS.md`](lovasz/SHIFTS_REFLECTIONS.md) settles it for the Weyl group of every finite root system with all its reflections, and for the groups generated by the transvections of a symplectic or quadratic form over the field with 2 elements, acting on any set, in Lean with nothing assumed. [`lovasz/SHIFTS_FORMS.md`](lovasz/SHIFTS_FORMS.md) does the same for orthogonal groups in characteristic other than 2, unitary groups and the reflection groups G(m, p, n), each with all its reflections, and [`lovasz/SHIFTS_SYMPLECTIC.md`](lovasz/SHIFTS_SYMPLECTIC.md) for symplectic groups over every finite field with all transvections. [`lovasz/PEELING.md`](lovasz/PEELING.md) shows that, under stated conditions, a counterexample to the conjecture gives a smaller one on the cosets of a subgroup, and gives Hamilton cycles for large families of generators of symmetric and alternating groups, fully checked in Lean. [`lovasz/NORMAL_LIFTS.md`](lovasz/NORMAL_LIFTS.md) gives a condition under which a Hamilton cycle lifts through a normal subgroup of odd order when (ab)³ = 1, and one for subgroups of any order that uses a short closed walk of the quotient, both in Lean. The full conjecture remains open.

[`lovasz/TWO_GENERATORS.md`](lovasz/TWO_GENERATORS.md) treats groups with two generators that are not involutions. If their orders are 4 and 4, or 4 and 6, the Cayley graph has a Hamilton cycle. If both are 6, it has a Hamilton path, and a cycle if it is not bipartite. It is fully proved in Lean and was checked by a second AI session, but by no independent expert. The case 4 and 4 follows from a theorem of Kotzig (1968). It also has a Hamilton cycle for a of order 4 and b of order 2k with a² = bᵏ, if k is odd or 4 (in Lean, also checked by a second AI session), and for a of order 4 and b of any order when a certain subgroup of index 2 is generated by two explicit elements (in Lean, also checked by a second AI session). The method can fail for other orders, and the page states a conjecture about when it works.

[`lovasz/ORDER4.md`](lovasz/ORDER4.md) proves a Hamilton cycle whenever (ab)³ = 1 and |ac| or |bc| is 4. It was checked by a second AI session but by no independent expert. It is proved in Lean with nothing assumed ([`lovasz/lean/Order4`](lovasz/lean/Order4/README.md)).

[`lovasz/FACE.md`](lovasz/FACE.md) proves a Hamilton cycle when |ac| and |bc| are both even and every extra relation is long enough, with an explicit bound (more letters a than the smaller of the two orders). It is proved in Lean with nothing assumed ([`lovasz/lean/Face`](lovasz/lean/Face/README.md)).

[`lovasz/FACE_DENSE.md`](lovasz/FACE_DENSE.md) replaces the condition on relations, for large |bc|, by a condition that can be checked on a single face. All tested groups PGL(2, q) and PSL(2, q) satisfy it.

[`lovasz/FACE_ANY.md`](lovasz/FACE_ANY.md) and [`lovasz/FACE_SMALL.md`](lovasz/FACE_SMALL.md) remove that condition: when |ac| is even, at most |bc|, and ⟨b, c⟩ meets a⟨b, c⟩a only in 1, there is a Hamilton cycle for |bc| ≥ 36, and for |bc| ≥ 20 by a second proof. The result for |bc| ≥ 20 is proved in Lean with nothing assumed ([`lovasz/lean/FaceAny`](lovasz/lean/FaceAny/README.md)). Smaller cases with a condition on one face, and faces that visit points several times, are in Lean too ([`lovasz/lean/FaceSmall`](lovasz/lean/FaceSmall/README.md)).

[`lovasz/FACE_ALL.md`](lovasz/FACE_ALL.md) removes the bound on |bc|: when |ac| is even, 4 ≤ |ac| ≤ |bc|, and ⟨b, c⟩ meets a⟨b, c⟩a only in 1, there is always a Hamilton cycle. This is proved in Lean with nothing assumed, by a shorter count ([`lovasz/lean/FaceAll`](lovasz/lean/FaceAll/README.md)).

[`lovasz/EXPLODE.md`](lovasz/EXPLODE.md) needs no condition on |ac|: when |bc| is even and at least 21,000 and ⟨b, c⟩ meets a⟨b, c⟩a only in 1, there is a Hamilton cycle. It changes the cycles around one point instead of along a closed walk. Proved in Lean with nothing assumed. [`lovasz/EXPLODE_SHARP.md`](lovasz/EXPLODE_SHARP.md) removes the lower bound: every even |bc| is enough, also in Lean. [`lovasz/EVEN_OVERLAP_SMALL.md`](lovasz/EVEN_OVERLAP_SMALL.md) allows a larger intersection: if |bc| is even and the intersection contains only powers of bc, there is always a Hamilton cycle, and also if it contains a reflection r and (rb)², again in Lean. [`lovasz/TWO_FACES.md`](lovasz/TWO_FACES.md) treats a part of the last family of very short relations (ab commutes with c(ab)c): if ⟨b, c⟩ meets a⟨b, c⟩a only in 1, |bc| at least 2|ac| + 2 is enough, of either parity, when 2|ac| + 2 explicit points are different. Also in Lean.

[`lovasz/ODD_ORDERS.md`](lovasz/ODD_ORDERS.md) allows |ac| and |bc| to be both odd: when no extra relation has at most 4 letters a and |bc| is large against log |G| / log |bc|, there is a Hamilton cycle. Proved in Lean with nothing assumed ([`lovasz/lean/OddOrders`](lovasz/lean/OddOrders/README.md)).

[`lovasz/SHORT_CHAINS.md`](lovasz/SHORT_CHAINS.md) allows such short relations too: for ⟨b, c⟩ ∩ a⟨b, c⟩a = 1 there is a Hamilton cycle if |bc| is large against the number of common neighbours of two cosets of ⟨b, c⟩. Proved in Lean with nothing assumed ([`lovasz/lean/SmallTurns`](lovasz/lean/SmallTurns/README.md)).

[`lovasz/MANY_NEIGHBOURS.md`](lovasz/MANY_NEIGHBOURS.md) removes the condition on common neighbours when ⟨b, c⟩ and a⟨b, c⟩a share only 1, some relation has 4 letters a but none has 3, and |bc| ≥ 10¹⁸. Proved in Lean with nothing assumed ([`lovasz/lean/ManyNeighbours`](lovasz/lean/ManyNeighbours/README.md)).

[`lovasz/DENSE.md`](lovasz/DENSE.md) removes the condition on common neighbours completely for very large |bc|: if ⟨b, c⟩ and a⟨b, c⟩a share only 1, some relation has 3 or 4 letters a, and |bc| ≥ 10⁸³⁶, there is a Hamilton cycle. Proved in Lean with nothing assumed ([`lovasz/lean/Dense`](lovasz/lean/Dense/README.md)). [`lovasz/DENSE_SHARP.md`](lovasz/DENSE_SHARP.md) lowers the bound to 10⁴², and there no relation is needed ([`lovasz/lean/DenseSharp`](lovasz/lean/DenseSharp/README.md)).

[`lovasz/ODD_OVERLAP.md`](lovasz/ODD_OVERLAP.md) treats groups in which ⟨b, c⟩ and a⟨b, c⟩a overlap: the results of ODD_ORDERS.md and SHORT_CHAINS.md when the overlap consists of powers of bc and has odd order, and a result for overlaps that contain a reflection. It also removes a condition from CORE_LOOPS.md. Proved in Lean with nothing assumed ([`lovasz/lean/OddOverlap`](lovasz/lean/OddOverlap/README.md), [`lovasz/lean/Reflection`](lovasz/lean/Reflection/README.md)).

[`lovasz/OVERLAP_LARGE.md`](lovasz/OVERLAP_LARGE.md) removes the condition on common neighbours there in most cases, if |bc| is very large compared with the number of powers of bc in the overlap, and lists what is left. If |bc| is odd and the overlap contains a reflection, nothing else is needed. Proved in Lean with nothing assumed ([`OverlapDense`](lovasz/lean/OverlapDense/README.md), [`ReflDense`](lovasz/lean/ReflDense/README.md), [`EvenOverlap`](lovasz/lean/EvenOverlap/README.md), [`OverlapOrder3`](lovasz/lean/OverlapOrder3/README.md)).

[`lovasz/ODD_DEGREE.md`](lovasz/ODD_DEGREE.md) joins these results: if (ab)³ = 1, |bc| is odd, and |bc| is at least 10⁸⁸⁰ times the number of powers of bc in the overlap, there is a Hamilton cycle, with no other condition. Proved in Lean with nothing assumed ([`lovasz/lean/OddDegree`](lovasz/lean/OddDegree/README.md)). [`lovasz/NO_CHAIN_LARGE.md`](lovasz/NO_CHAIN_LARGE.md) is the step for groups of any size without short relations, and [`lovasz/EVEN_REFLECTION.md`](lovasz/EVEN_REFLECTION.md) treats |bc| even when the overlap contains a reflection. [`lovasz/EVEN_LARGE.md`](lovasz/EVEN_LARGE.md) removes a condition of EXPLODE.md in most cases and settles the reflection bcb completely and the reflection c in most cases. [`lovasz/EVEN_CASES.md`](lovasz/EVEN_CASES.md) treats |bc| even: if the overlap contains only powers of bc and a point has at least 168,000 neighbours, there is a Hamilton cycle; if it contains other elements, a bound that is linear in the number of common neighbours of two points is enough. [`lovasz/ODD_SHARP.md`](lovasz/ODD_SHARP.md) lowers 10⁸⁸⁰ to 10⁴². [`lovasz/CHAINS.md`](lovasz/CHAINS.md) needs only |bc| of a few million when the overlap is trivial and the closed chains of three hexagons are of one type.

[`lovasz/LARGE_DEGREE.md`](lovasz/LARGE_DEGREE.md) joins the results for large |bc|: if (ab)³ = 1 and |bc| is at least 4,292,470 times the number of powers of bc in the overlap, there is a Hamilton cycle, with no other condition. In some cases far less is enough, for example any odd number of times, if the overlap contains a reflection. For a trivial overlap |bc| ≥ 4,210,850 is enough ([`lovasz/CHAINS.md`](lovasz/CHAINS.md)). Proved in Lean with nothing assumed ([`lovasz/lean/AllLarge`](lovasz/lean/AllLarge), [`lovasz/lean/MixedTop`](lovasz/lean/MixedTop)).

[`lovasz/STRAIGHT.md`](lovasz/STRAIGHT.md) has no condition on |ac| and |bc|, which may both be odd: if (ab)³ = 1, |abac| is at least 27, or even and at least 6, and ⟨aba, c⟩ meets a⟨aba, c⟩a only in 1, there is a Hamilton cycle. Under similar conditions the same method gives Hamilton cycles for an involution and an element of order 6, for two generators of order 6, and for a generator a of order 6 with a generator b of any even order, if G has a subgroup of index 2 that does not contain b and is generated by a², ba or by a, bab⁻¹. This includes bipartite graphs in which choosing one matching in every hexagon never gives a single cycle. Under similar conditions the same is proved for cubic vertex-transitive graphs in which every vertex is on exactly one 6-cycle, also if they are not Cayley graphs, and for two generators a, b of any orders with (ab)³ = 1, if |aba| is even and at least 6, or odd and at least 25 and one of a², b², ab⁻¹ has order 2. An example with |aba| odd is a pair of generators of SL(2, q) for every power q ≥ 32 of 2. Proved in Lean with nothing assumed ([`lovasz/lean/Straight`](lovasz/lean/Straight)).

[`lovasz/STRAIGHT_OVERLAP.md`](lovasz/STRAIGHT_OVERLAP.md) allows an overlap in the first of these results. Let (ab)³ = 1 and D = ⟨aba, c⟩, and let D ∩ aDa consist of k powers of abac. If |abac| ≠ 3k, there is a Hamilton cycle, with no condition on k, |ac| and |bc|. This covers, for example, groups of matrices in which −1 is a power of abac. [`lovasz/STRAIGHT_THREE.md`](lovasz/STRAIGHT_THREE.md) removes the condition |abac| ≠ 3k. Proved in Lean with nothing assumed ([`lovasz/lean/StraightOverlap`](lovasz/lean/StraightOverlap) for k a power of 2, [`lovasz/lean/StraightRot`](lovasz/lean/StraightRot) for every k, [`lovasz/lean/StraightThree`](lovasz/lean/StraightThree) for |abac| = 3k). No independent expert has reviewed it.

[`lovasz/THREE_ORDERS.md`](lovasz/THREE_ORDERS.md) joins this with an older loop result. Let (ab)³ = 1, let |ac| be odd, and let ⟨aba, c⟩ meet a⟨aba, c⟩a only in 1. Then there is a Hamilton cycle if a coset of ⟨b, c⟩ has at least 100 neighbours. Without overlap of ⟨b, c⟩ and a⟨b, c⟩a this means |bc| ≥ 50. If none of ⟨b, c⟩, ⟨a, c⟩ and ⟨aba, c⟩ overlaps, only finitely many triples of orders |ac|, |bc|, |abac| stay open: all three odd, |abac| at most 25 and the other two less than 2|abac|. If ⟨aba, c⟩ has odd index, there is a Hamilton cycle with no other condition. The same holds if ⟨aba, c⟩ and a⟨aba, c⟩a share exactly k powers of abac and |abac|/k is odd and at least 47. They may share other elements too. Proved in Lean with nothing assumed ([`lovasz/lean/ThreeOrders`](lovasz/lean/ThreeOrders), [`lovasz/lean/ThreeRefl`](lovasz/lean/ThreeRefl), [`lovasz/lean/ThreeLift`](lovasz/lean/ThreeLift)).

[`lovasz/THIRD_SQUARE.md`](lovasz/THIRD_SQUARE.md) settles one kind of overlap completely. Let (ab)³ = 1, and let ⟨aba, c⟩ and a⟨aba, c⟩a share an element r that is not a power of abac, such that (r · aba)² is a power of abac that they share too. Then there is a Hamilton cycle, with no other condition. Proved in Lean with nothing assumed ([`lovasz/lean/ThreeEven`](lovasz/lean/ThreeEven)). No independent expert has reviewed it.

[`lovasz/STRAIGHT_FOUR.md`](lovasz/STRAIGHT_FOUR.md) adds |abac| = 2 and 4 to the straight walk. So if (ab)³ = 1 and none of the three dihedral groups overlaps, there is a Hamilton cycle, unless |ac|, |bc| and |abac| are all odd, |ac| and |bc| are less than 2|abac|, and |abac| ≤ 25. It also lists what is left when |bc| is even: each of the three dihedral groups must be exceptional at the same time. In Lean, nothing assumed. No independent expert has reviewed it.

[`lovasz/short_abac/SHORT_ABAC.md`](lovasz/short_abac/SHORT_ABAC.md) lowers the bound 27 for odd |abac| to 5. So if (ab)³ = 1 and none of the three dihedral groups overlaps, there is always a Hamilton cycle. Both are proved in Lean with nothing assumed. No independent expert has reviewed it. Groups with overlaps remain open.

[`lovasz/OPEN_CASES.md`](lovasz/OPEN_CASES.md) lists what is still open for (ab)³ = 1. In every open group ⟨aba, c⟩ and a⟨aba, c⟩a have a common element that is not a power of abac.

[`lovasz/ANY_BAGS.md`](lovasz/ANY_BAGS.md) has a tree theorem for triples of points that are joined in any way, with no condition on common neighbours. So if (ab)³ = 1, |bc| ≥ 100 and ⟨b, c⟩ shares with its conjugate by a exactly 1 and a reflection r = (cb)ᵏb, (rb)² ≠ 1 and 10|k| ≤ |bc| + 5, there is a Hamilton cycle. In Lean, nothing assumed.

[`lovasz/FACE_OVERLAP.md`](lovasz/FACE_OVERLAP.md) has partial results when ⟨b, c⟩ and a⟨b, c⟩a overlap, or when the face visits points several times, and lists which groups are left. Everything it marks as proved is proved in Lean with nothing assumed ([`lovasz/lean/FaceOverlap`](lovasz/lean/FaceOverlap/README.md)).

[`lovasz/VERTEX_LINK.md`](lovasz/VERTEX_LINK.md) treats the class left open there in which a face is the set of all neighbours of a point: a Hamilton cycle if two points never have too many common neighbours. The same holds for every group that has a normal subgroup inside ⟨bc⟩ with such a quotient. Its Theorems A, B, C and D are proved in Lean with nothing assumed ([`lovasz/lean/VertexLink`](lovasz/lean/VertexLink/README.md)).

[`lovasz/FACE_CYCLES.md`](lovasz/FACE_CYCLES.md) continues `FACE_OVERLAP.md`: partial results for faces that leave several cycles or visit more than half as many points as a point has neighbours. It has no Lean proof yet.

[`lovasz/ONE_CYCLE.md`](lovasz/ONE_CYCLE.md) proves half of a possible general argument: switching along one symmetric closed walk, which every such group has, leaves a single cycle when |ac| or |bc| is odd (and X is bipartite and the matching quotient is even). [`lovasz/LOOP_SURFACE.md`](lovasz/LOOP_SURFACE.md) counts the cycles left by switching along any closed walks of this kind, and [`lovasz/FOREST_STEPS.md`](lovasz/FOREST_STEPS.md) has partial steps towards the other half. [`lovasz/ORDER3.md`](lovasz/ORDER3.md) proves a Hamilton cycle when also (bc)³ = 1 and |ac| is odd. [`lovasz/NO_SHORT_RELATIONS.md`](lovasz/NO_SHORT_RELATIONS.md) proves one when |ac| and |bc| are at least 4, not both even, and the group has no extra relation up to a certain length. [`lovasz/EXPLICIT_LENGTH.md`](lovasz/EXPLICIT_LENGTH.md) gives that length as a number and names some groups it covers. [`lovasz/CONNECTED.md`](lovasz/CONNECTED.md) has notes on a possible route to all remaining groups of this kind: outside finitely many short relations, some closed walk leaves the untouched hexagons connected. The other half of that route is not proved. [`lovasz/two_letter/SHORTEST_TWO_LETTER.md`](lovasz/two_letter/SHORTEST_TWO_LETTER.md) states a computed conjecture that would settle most of the remaining cases, with partial proofs beside it. [`lovasz/order6/ORDER6.md`](lovasz/order6/ORDER6.md) proves a Hamilton cycle, with computer help, when ⟨b, c⟩ ∩ a⟨b, c⟩a = 1 and (|ac|, |bc|) is (6, m) with m ≥ 5 or one of seven other pairs. This is also proved in Lean, with every computer check replaced by a certificate that Lean checks ([`lovasz/lean/OrderSix`](lovasz/lean/OrderSix/README.md)). [`lovasz/order5/ORDER5.md`](lovasz/order5/ORDER5.md) and [`lovasz/order57/ORDER57.md`](lovasz/order57/ORDER57.md) do the same for |ac| = |bc| = 5 and for the orders 5 and 7. The first also shows for every odd |bc| ≥ 5 and |ac| ≥ 5 that only relations with 3 or 4 letters a and a finite list of coincidences can cause trouble. All of this is proved in Lean ([`lovasz/lean/OrderFive`](lovasz/lean/OrderFive/README.md), [`lovasz/lean/OrderFiveSeven`](lovasz/lean/OrderFiveSeven/README.md)). [`lovasz/order77/ORDER77.md`](lovasz/order77/ORDER77.md) does the same for |ac| = |bc| = 7 up to a list of exceptions, which [`lovasz/order77/EXCEPTIONS.md`](lovasz/order77/EXCEPTIONS.md) and [`lovasz/order77/last_pairs/LAST_PAIRS.md`](lovasz/order77/last_pairs/LAST_PAIRS.md) remove (computer-assisted, not in Lean). [`lovasz/order59/ORDER59.md`](lovasz/order59/ORDER59.md) treats the orders 5 and 9 in the same way (computer-assisted, not in Lean). [`lovasz/middle/MIDDLE.md`](lovasz/middle/MIDDLE.md) gives a Hamilton cycle for every prime |bc| ≥ 7,200 when ⟨b, c⟩ ∩ a⟨b, c⟩a = 1, and lower bounds than before for other odd |bc| (not in Lean). [`lovasz/sparse/SPARSE.md`](lovasz/sparse/SPARSE.md) gives a Hamilton cycle for every |bc| ≥ 21 if there is no relation with at most 4 letters a, for any |ac| and any number of cosets of ⟨b, c⟩. This is proved in Lean with nothing assumed ([`lovasz/lean/Sparse`](lovasz/lean/Sparse/README.md)). [`lovasz/small_m/SMALL_M.md`](lovasz/small_m/SMALL_M.md) does the same for 7 ≤ |bc| ≤ 20, and for |bc| = 6 or 5 if |ac| ≥ 5 and there is no extra relation with at most 18 or 28 letters a ([in Lean](lovasz/lean/SmallM/README.md)), and for |bc| ≥ 100 J when ⟨b, c⟩ ∩ a⟨b, c⟩a = 1, where J is the largest number of common neighbours of two cosets ([in Lean](lovasz/lean/FewCommon/README.md) with 400 J). [`lovasz/pgl2/PGL2.md`](lovasz/pgl2/PGL2.md) treats large |bc| in PGL(2, q), and [`lovasz/large_odd/LARGE_ODD.md`](lovasz/large_odd/LARGE_ODD.md) gives sufficient conditions for large odd |bc|. Both are proved in Lean ([`lovasz/lean/Pgl2`](lovasz/lean/Pgl2/README.md), [`lovasz/lean/LargeOdd`](lovasz/lean/LargeOdd/README.md)). [`lovasz/HEXAGON_WORDS.md`](lovasz/HEXAGON_WORDS.md) settles a family that the loop method cannot reach, by one explicit word, and [`lovasz/RING_WORDS.md`](lovasz/RING_WORDS.md) does so for large parts of a second family, both fully checked in Lean. [`lovasz/CORE_LOOPS.md`](lovasz/CORE_LOOPS.md) extends the loop method to walks that close up only modulo a normal subgroup of ⟨bc⟩, also in Lean. [`lovasz/any_hexagons/ANY_HEXAGONS.md`](lovasz/any_hexagons/ANY_HEXAGONS.md) and [`lovasz/abac_limits/ABAC_LIMITS.md`](lovasz/abac_limits/ABAC_LIMITS.md) have partial results for the rest: when switching any hexagons can work, and what a failure for infinitely many groups with fixed orders would look like.

[`lovasz/RANDOM_SL2.md`](lovasz/RANDOM_SL2.md) proves that a constant number of random generators of SL(2, p) gives a Cayley graph with a Hamilton cycle, for almost all choices and all large p. It is checked in Lean, with three published theorems as stated assumptions.

[`lovasz/ODD_TREES.md`](lovasz/ODD_TREES.md) proves that every connected graph with minimum degree at least 3 has a spanning tree with an odd number of matchings, and uses it (with [`lovasz/KLEIN.md`](lovasz/KLEIN.md)) to give a Hamilton cycle for every finite group generated by involutions a, b, c with |bc| = 2r and aba = (bc)^r. Both are fully checked in Lean.

[`lovasz/SQUARE_NORMAL.md`](lovasz/SQUARE_NORMAL.md) treats three involutions a, b, c with |ab| of any size when the powers of (ab)² form a normal subgroup. There is a Hamilton cycle if |ab| is a power of 2, and also whenever c commutes with (ab)², with no condition on any order. There is one too if c inverts (ab)² and the genus of a map behind the group is large enough for the number of odd primes in |ab|; for one odd prime "not a sphere" is enough. And there is one if c inverts (ab)², (ac)² is a power of (ab)² and the order of (ab)² is a power of an odd prime. All of this is proved in Lean with nothing assumed ([`lovasz/lean/SquareNormal`](lovasz/lean/SquareNormal)).

[`lovasz/PARALLEL.md`](lovasz/PARALLEL.md) treats three involutions a, b, c with |ab| = 4 when some power (bc)^e commutes with ab. There is a Hamilton cycle if the order of (bc)^e is at least 735, or more than 48e, with no condition on the quotient by this power. It is proved in Lean with nothing assumed ([`lovasz/lean/Parallel`](lovasz/lean/Parallel)).

[`lovasz/OBSTRUCTIONS.md`](lovasz/OBSTRUCTIONS.md) looks for a counterexample to the Lovász conjecture. None was found. It proves (also in Lean) that cut, toughness and comb conditions can never be the reason for one, and reports a computer check of all vertex-transitive graphs with at most 47 vertices.

[`lovasz/NEAR_SPANNING.md`](lovasz/NEAR_SPANNING.md) proves that a cubic vertex-transitive graph of large girth has a cycle through nearly all vertices, and the same for Cayley graphs with a generator of large order. It is checked in Lean, with two results of a 2026 preprint as stated assumptions.

[`lovasz/WIDER.md`](lovasz/WIDER.md) widens the random walk result to integer matrices modulo every large q, a family of 3 × 3 matrices, and almost all generators of PSL(2, q) and PGL(2, q) of this kind.

## Sorting with the fewest Big-3 flips

Sawada and Williams also conjecture that the minimum number of Big-3 flips needed to sort a stack can be computed in polynomial time. That is **still open**. [`sorting/THEOREM.md`](sorting/THEOREM.md) proves an approximate version for plain pancakes: a polynomial-time method that is within O(n log² n) flips of the minimum.

## Related: the flips n, n − 1 and 2

[`flips_2/PROOF.md`](flips_2/PROOF.md) proves that the network with these three flips also has a Hamilton cycle for every n ≥ 4. The proof is an induction with a finite computer check, and the cycles were walked in full for n = 4 to 12. The author of this repository has reviewed it; no independent expert or referee has.

[`flips_k/SHORT_PROOF.md`](flips_k/SHORT_PROOF.md) extends this to the flips n, n − 1 and k: for every k ≥ 2 and every n ≥ 110 k log₂ k, a Hamilton cycle exists whenever the three flips reach all stacks. ([`flips_k/PROOF.md`](flips_k/PROOF.md) is an earlier, longer proof for n ≥ 1000 k² log₂ k.) Both theorems, for the flips n, n − 1, 2 and for the flips n, n − 1, k, are fully checked in Lean with nothing assumed: [`flips_2/lean`](flips_2/lean/README.md) and [`flips_k/lean`](flips_k/lean/README.md). The author of this repository has reviewed them; no independent expert or referee has.
