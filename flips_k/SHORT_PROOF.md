# A shorter proof for the flips n, n − 1 and k, with a better bound

**Status.** Fully checked in Lean, with nothing assumed: [`lean`](lean/README.md). Written by an AI session, 26 December 2026. This text explains the Lean proof. The author of this repository has reviewed it; no independent expert or referee has.

> **Theorem.** Let k ≥ 2, let c be any rearrangement of the first k places with c² = 1, not the identity, and let n ≥ 110 k log₂ k. Then every connected component of the graph on the n! stacks with the moves rₙ, rₙ₋₁ and c has a Hamilton cycle.
>
> In particular, for c = r_k: whenever the flips n, n − 1, k reach all n! stacks, all stacks can be listed once each, in a circle, with every step one of these three flips.

[`PROOF.md`](PROOF.md) proves this for n ≥ 1000 k² log₂ k. The idea of the joint is the same. The rest is simpler: a counting lemma (section 3) replaces the colours, the codewords and the choice of classes.

Circles, gaps, squares and switching are as in `PROOF.md`, section 2.

## 1. Only connectivity matters

Choose a set of squares to switch. Then "flip n − 1" is one pairing of the stacks, and "c on the switched squares, flip n elsewhere" is another. Together they split the stacks into closed cycles. So if the two pairings connect a whole component, they form one cycle through it. From now on "connected" means connected by these two pairings.

Two facts are used all the time.

- **(A)** If the members of the newly switched squares lie on different old cycles, one gap to each cycle, then nothing gets disconnected, and the four members of each new square get connected. *Reason:* an old cycle cut at one gap is still a path between the two ends of the cut.
- **(B)** Suppose we change what is switched only inside a set I of stacks, and all of I is connected afterwards. Then nothing gets disconnected.

## 2. Blocks, states and clusters

Read each circle from pancake 0, in the direction of its smaller neighbour. This is its **standard reading**. Block j is the set of positions jk, …, (j + 1)k − 1. Two neighbouring blocks 2q − 1 and 2q form a **region**, with a gap in the middle. Using c at this gap changes one of the two blocks.

Fix a place t with c(t) ≠ t. The **state** of a block is 0 or 1, according to which of the two pancakes at the places t and c(t) of the block is the larger one. Using c on a block changes its state and no other block's state.

We use these blocks:

- two pairs of regions, blocks 3–6 and 9–12;
- m more regions, blocks 13, …, 2m + 12;
- a **reserve** of further blocks up to B − 1, with (B + 8)k ≤ n.

A **cluster** is the set of circles obtained from one circle by using c on blocks 3–6, 9–12 and 13, …, 2m + 12. A **slice** is the part of a cluster where the last 2m blocks have given states. It has 2⁸ circles.

**Lines.** For each slice we are free to say which of the two pairs of regions comes first. Then the regions have an order, in which the other pair and the m regions follow. For each region in turn we switch the squares at its gap on the circles where all blocks earlier in the order have state 0. (For the second region of the first pair, the first region must be in state (1, 0) instead.) At each stage, the old cycles are the sets of circles that differ only in earlier blocks, and each contains one gap to be switched. So (A) applies, and in the end every cluster is connected.

In the first pair, take the 16 circles that differ only in these four blocks. The one with state 0 is the **root**. The other 15 carry no other lines.

## 3. Choosing without conflicts

**Lemma.** Each index i has a finite set Vᵢ of candidates, and some pairs of candidates are in conflict. Suppose there are numbers βᵢ > 0 with 2βᵢ ≤ |Vᵢ|, and for every candidate x the sum of 1/βⱼ over all candidates y in conflict with x, with j the index of y, is at most ½. Then one can choose one candidate for each index with no conflict.

*Proof.* Let N(S) be the number of choices without conflict for the indices in S. We show N(S ∪ {v}) ≥ βᵥ N(S) by induction on |S|. There are |Vᵥ| N(S) ways to extend a choice by a candidate for v. For given x ∈ Vᵥ and y ∈ Vⱼ in conflict, the number of choices for S that contain y is at most N(S \ {j}) ≤ N(S)/βⱼ. So at most |Vᵥ| N(S)/2 extensions have a conflict, and at least |Vᵥ| N(S)/2 ≥ βᵥ N(S) have none. ∎

## 4. Which squares we use

A gap is **far** if the k places on each side of it do not contain pancake 0 or its neighbours. Using c at a far gap keeps the standard reading.

- **Far squares.** For each circle and far gap g, consider the squares obtained by changing the states of the cluster's blocks that the square does not meet. We use one of them. A square meets at most three neighbouring blocks, so it misses one of the two pairs of regions. We choose that pair to come first in the slices of its four members, set the missed blocks 3–12 to state 0, and leave the states of the missed blocks 13, …, 2m + 12 to be chosen. That gives at least 2^(2m − 3) candidates.
- **Near squares.** For each circle and each other gap, consider the squares obtained by changing the reserve blocks. We use one of them. That gives 2^b candidates, where b is the number of reserve blocks.

Two far squares are in conflict if they have members in the same slice. A far and a near square are in conflict if a member of the near square lies in a slice of a member of the far one. Two near squares are in conflict if they have members in the same cluster.

**Counting.** A slice contains 2⁸ circles. A far candidate is determined by a member, its gap and which of the four members it is. So at most 2¹⁰ n far candidates have a member in a given slice. In the same way, at most 2⁴ n near candidates have a member on a given circle. So

- a far candidate is in conflict with at most 2¹² n far and 2¹⁴ n near candidates;
- a near candidate is in conflict with at most 2¹³ n far and 2^(2m + 15) n near candidates.

Take β = 2^(2m)/16 for far squares and β = 2^b/2 for near squares. The lemma applies if 2^(2m) ≥ 2¹⁹ n and 2^b ≥ 2¹⁸ n · 2^(2m).

## 5. Joining

**Near squares.** Switch the chosen near squares.

*The four members lie in different clusters.* Seen from one member, another one differs by a non-trivial change near pancake 0. If both were in one cluster, a rotation or reflection of the circle would undo this change, up to a change of the cluster's blocks. It would then fix two neighbouring places in the reserve, so it would be the identity. But the two changes concern different places.

There are no conflicts, so each cluster meets at most one chosen near square, at one gap. By (A) the four members get connected and nothing is disconnected.

**Far squares.** Take the chosen far squares one after another. Each member is the root of a set of 16 circles as in section 2. Because there are no conflicts, these four sets are used by no other chosen square. Let I be the set of stacks on the 4 · 15 other circles, together with the part of the four roots between the two gaps of the first pair. The rest of the graph enters I at eight ends, two for each root, and following the cycles outside I pairs these ends up. This is one of 105 pairings.

*Finite check.* For each of the 105 pairings, one can choose

- for each of the four sets one of six patterns of five lines, in which the root lies on one line only, and
- a set U of at most three of the 15 non-zero states,

so that, after switching the square on the circles with state in U, all of I is connected. The choices are listed in `lean/FlipsK/Joint.lean`, and Lean's kernel checks them. (In 48 pairings there is nothing to do. The other 57 are the arrangements of `PROOF.md`, Lemma 4.)

By (B) nothing gets disconnected, and the four members get connected.

**End.** We show that each stack v is connected to v·c.

1. Clusters are connected. A far square and the chosen one in its place have members in the same clusters. So the claim holds at far gaps.
2. The gaps of the reserve blocks are far, also after a change near pancake 0, which moves pancake 0 by fewer than 2k places. So by 1, changing reserve blocks stays within a connected set.
3. At a near gap, the chosen square differs from the given one only in reserve blocks. So by 2 the claim holds there as well.

Circles are connected too. So each connected component of the graph is connected by the two pairings, and section 1 gives the Hamilton cycle. ∎

## 6. The numbers

Let 2^L be the least power of 2 with n ≤ 2^L. Take 2m as the even number in {L + 19, L + 20} and b = 2m + L + 18 reserve blocks. This needs B = 13 + 2m + b = 31 + 4m + L, so B + 8 ≤ 79 + 3L. It is enough that k(79 + 3L) ≤ n, and this follows from n ≥ 110 k log₂ k.

## 7. What is left open

Smaller n for k ≥ 3, and k close to n. The bound k(79 + 3L) ≤ n is about 3k log₂ n for large n. We did not try to improve the constants.
