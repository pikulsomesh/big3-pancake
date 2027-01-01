# Hamilton cycles with the flips n, n − 1 and 2

**Status.** A written proof for every n ≥ 10 that uses a finite computer check (one base case and four small cases, section 7), and explicit cycles for n = 4 to 9. By an AI session, 26 December 2026. A second AI session re-derived sections 1 to 5, rewrote the finite checks independently, and found no gap. The theorem is also fully checked in Lean, for every n ≥ 4 and with nothing assumed ([`lean`](lean/README.md)). The author of this repository has reviewed it; no independent expert or referee has.

Write r_k for the flip of the top k pancakes.

> **Theorem.** For every n ≥ 4 the graph Cay(Sₙ; rₙ, rₙ₋₁, r₂) has a Hamilton cycle: all n! stacks can be listed once each, in a circle, with every step one of the flips n, n − 1, 2.

No two of the three flips have a product of order 3 when n ≥ 5 (the orders are n, 4 and 4), so the methods in `../lovasz`, which need (ab)³ = 1, do not apply. The graph is also different from Big-3 (`../explicit_rule`).

**What was known.** These three flips generate Sₙ (Bass and Sudborough 2003). [Konstantinova and co-authors](https://arxiv.org/abs/2511.16959) report by computer that cubic pancake graphs are Hamiltonian for n ≤ 7. We found no proof for all n for this family, in a web search only. "Not found" does not mean new.

**Idea.** The flips n and n − 1 alone split the stacks into cycles, one for each circular arrangement. The 8-cycles made by the flips n and 2 join them. We build one cycle inside a window of w beads and pass from w to w + 1 by joining w + 1 relabelled copies. What a joint does depends only on the cyclic order in which each copy meets six special words, and only three orders P, Q, R ever occur, each leading to the next. So a finite check covers all n.

## 1. A traveller on circles

Read a stack s₁…sₙ as a circle of n beads, a gap between sₙ and s₁, and a reading direction. Then rₙ keeps circle and gap and reverses the reading, and rₙ₋₁ moves the gap across the bead sₙ and reverses the reading. r₂ swaps two neighbouring beads next to the gap.

The products rₙr₂ have order 4 (n ≥ 4), so the flips n and 2 alone form 8-cycles. The **square** at a gap x y | z w is the 8-cycle on the four circles obtained by swapping x, y, or z, w, or both, all with this gap. Different squares have no stack in common, and each pair (circle, gap) lies in exactly one.

Choose a set T of squares to **switch**. Use every rₙ₋₁ edge, the r₂ edges in switched squares, and the rₙ edges elsewhere. Every stack then has two chosen edges, so this is a union of disjoint cycles. Following one means travelling round a circle:

- at an unswitched gap the traveller goes straight on;
- at a switched gap x y | z w, a traveller coming from the left swaps z and w and turns back, leaving to the left past y. A traveller coming from the right swaps x and y and leaves to the right. **(1)**

(Coming from the left, the stack is z w … x y. The flip r₂ gives w z … x y, and rₙ₋₁ then moves the gap to the left across y.)

Fix a direction for each circle in a way that is respected by the swaps used. A turn changes the circle by one swap and reverses the travel. So we may let the traveller always move right on arrangements of one parity and left on the others. Each pair (circle, gap) is then visited once in all, and each cycle of the graph is one cycle of this motion.

## 2. Windows

Let w ≥ 6. A word is a permutation of w different letters, w₁…w_w in positions 1 to w. Gap g is between positions g and g + 1. Imagine the word as part of a larger circle whose other beads stay fixed. The part of the circle from gap w − 1 through the outside to gap 1 is the **outer arc**.

A **window cycle** H_w is a set of switched squares at the gaps 2, …, w − 2 for which the motion (1) is a single cycle through all w! words. Even words move right, odd words move left. The gaps 1 and w − 1 and everything outside are never switched, so H_w passes each word's outer arc once and in one piece. This puts the w! words in a cyclic order, the order of H_w.

*Relabelling.* A bijection ψ of the letters turns H_w into a window cycle ψH_w on other letters. If ψ, or the letters added outside, change the parity, the cyclic order is run backwards and right and left are exchanged. We call this a **flip**.

**Six-sets.** Let z be a 3-cycle of positions and τ a swap of two neighbouring positions not moved by z. For a word v let S = {v zⁱ τˢ : i = 0, 1, 2; s = 0, 1}. The words with the same i form a pair, one of them moving right (R), one left (L). The **type** of S is the cyclic order of its six symbols iR, iL in H_w, up to renaming the pairs 0, 1, 2 and up to a flip. We use

- **J-sets**: z on positions 1, 2, 3 and τ on w − 2, w − 1. All six words have the same last letter.
- **K-sets**: z on positions 1, 2, 3 and τ on w − 1, w.
- **L-sets**: z on positions 4, 5, 6 and τ on 2, 3. All six words have the same first letter.

Two disjoint sets of words are **unlinked** if one of them lies in a single arc between cyclically consecutive elements of the other. This is a symmetric relation.

Since z and τ act on positions and relabelling acts on letters, for two six-sets S, S′ of the same kind and any k, f there is exactly one bijection of letters that takes the word (i, s) of S to the word (i + k, s + f) of S′. **(2)**

## 3. Joints

**End joint.** Take two copies of H_w, the first followed by an outside letter a (cluster a), the second by b (cluster b). Let J₁ be a J-set in cluster a whose words end in b, so they read u x y b a. Let J₂ be a J-set in cluster b whose words are the same with the last two letters exchanged, u x y a b. Switch the three squares at gap w − 1 that contain these 12 words. By (1), a word moving right turns back by exchanging a and b, and a word moving left turns back by exchanging x and y.

**Start joint.** The mirror image, with L-sets: the words are p f g h … in one cluster and f p g h … in the other, where p and f are the bead before the window and the first letter in one cluster, and the other way round in the other. Switch the squares at the gap between the window's positions 1 and 2. A word moving right turns back by exchanging g and h, a word moving left by exchanging p and f.

In both cases the result is made of the arcs of the two old cycles between consecutive words of the two six-sets. Each arc is kept whole and run in its old direction. So how many cycles there are depends only on the two cyclic orders of six symbols and on how the two sets are matched, and by (2) the matching can be any of the six pairs (k, f).

**Lemma 1.** If the joint gives one cycle, then every set of words in one of the clusters that is unlinked from the switched set keeps its type and lies inside a single arc. Sets inside different arcs are unlinked, and two sets that were unlinked in the same cluster stay unlinked.

*Proof.* Such a set lies in one arc by definition, and the arc is traversed as before. Two unlinked sets in one arc stay unlinked, because their linear order in the arc is unchanged. ∎

**Lemma 2 (finite check, `check_types.py`).** Let

    P = (0L 0R 1R 2R 1L 2L),   Q = (0L 1L 2L 0R 1R 2R),   R = (0L 1L 2R 0R 2L 1R),
    M = (0L 1L 0R 2R 1R 2L).

1. For X = P, Q, R there is a matching for which an end joint of two J-sets of type X gives one cycle. The matching can be chosen so that, for one of the two choices of s, the six words (v zⁱ τˢ) b a and (v zⁱ τˢ) a b, i = 0, 1, 2, form a K-set in the new cycle of type X⁺, where P⁺ = Q, Q⁺ = R, R⁺ = P. (Here v zⁱ τˢ is the part of the word before b a.)
2. There is a matching for which a start joint of two L-sets of type M gives one cycle.

In part 1 the order is that of the outer arcs of the new words of length w + 1. These lie to the right of the switched gap. A right-moving word passes its outer arc after leaving that gap to the right, and a left-moving word before arriving at it from the right. The program uses exactly this rule.

The two J-sets need to be copies of each other with the same names of pairs, up to a flip. This is so in section 4, and in 2 likewise.

## 4. From w to w + 1

**Statement I(w).** There is a window cycle H_w with

- for each letter e a J-set J_e with last letter e, all of them relabelled copies of one six-symbol order, of type P, Q or R;
- a K-set K of type P, Q or R;
- for each letter f an L-set L_f with first letter f, all copies of one order of type M;

and all these 2w + 1 sets are disjoint and pairwise unlinked.

**Lemma 3.** For w ≥ 7, I(w) implies I(w + 1).

*Proof.* Words of w + 1 letters fall into w + 1 clusters by their last letter a. Put a relabelled copy ψ_aH_w in each. Choose ψ₁ freely. Given ψ_a, join cluster a to cluster a + 1 by an end joint: in cluster a use the copy of J_e with ψ_a(e) = a + 1, and in cluster a + 1 use the copy of some fixed J-set. By (2) the matching from Lemma 2 determines ψ_{a+1}, and it sends the last letter of that J-set to a. So in cluster a + 1 the J-set used for the next joint, whose last letter becomes a + 2, is a different one. The clusters 1, 2, …, w + 1 are joined one after another. Each joint switches J-sets that are unlinked from all the sets used before, so by Lemma 1 it acts as in Lemma 2 and leaves one cycle. Only gap w − 1 is used, which H_w leaves free. The result is a window cycle H_{w+1}.

*J-sets.* In each cluster a the copy of K, followed by a, is a J-set for w + 1 with last letter a. It has the type of K, or its flip, and is unlinked from all J-sets, so Lemma 1 applies.

*K-set.* Take the one from Lemma 2 at the joint of clusters 1 and 2. The later joints only insert pieces between its words, because the J-sets used there are unlinked from those of this joint. So its type stays X⁺. The sets J, L of the new list lie inside single arcs, and the words of the new K-set are ends of arcs, so they are unlinked and disjoint.

*L-sets.* An L-set of H_w followed by a is an L-set for w + 1. Cluster a has them for all first letters except a, and any other cluster has one for a. ∎

**Lemma 4 (base).** I(7) holds.

*Proof.* By computer (`tower.py`, function `check`). `base6.txt` holds a window cycle H₆, found by random search, with two J-sets, a K-set and one L-set. Joining seven copies of it, in an order found by search, gives H₇. The program follows H₇ through all its words and gaps, and verifies each part of I(7). ∎

So I(w) holds for all w ≥ 7.

The J-type at w + 1 is the K-type at w, and the K-type at w + 1 follows the J-type at w. From w = 7 the J-types are P, Q, Q, R, R, P, and then repeat with period 6. The first joint of type R is at w = 10. No window that large was built, so that case rests on the finite check of Lemma 2, which two independent programs confirm.

## 5. Closing the circle

Let n ≥ 10, w = n − 3, N = n − 1. In a circle of 1, …, n let p < q be the neighbours of n and read the circle in the direction n p W q. This names each circle once, with W a word of w letters. So the circles fall into N(N − 1)/2 clusters {p, q}. Put a copy of H_w in each, with relabellings to be chosen, and join:

1. For fixed p, join {p, q} to {p, q − 1} for q = N, N − 1, …, p + 2 by end joints. The circle n p … x y e | q with e = q − 1 has the form needed: exchanging the last window letter and q leads to cluster {p, q − 1}, still with p < q − 1.
2. Join {p, N} to {p + 1, N} for p = 1, …, N − 2 by start joints. Exchanging p with the first window letter p + 1 leads to cluster {p + 1, N}, with p + 1 < N.

These joints form a tree on the clusters. Going outwards from {1, N}, each joint determines the relabelling of the new cluster, by (2). A cluster uses at most two J-sets, whose last letters go to q + 1 and q − 1, and at most two L-sets, whose first letters go to p − 1 and p + 1. (A cluster {p, N} uses only one J-set.) So no set is used twice. Start and end joints use different gaps, both left free by H_w. All sets used in one cluster are unlinked, so by Lemma 1 and Lemma 2 each joint merges two cycles into one. At the end there is one cycle through all circles and gaps, that is, through all n! stacks. ∎ (n ≥ 10)

For n = 4, …, 9 the files `n4.txt` to `n9.txt` list the switched squares, one stack for each, and `walk.c` follows the cycle.

## 6. The rule form

Let S be the union of the switched 8-cycles. Starting anywhere, repeat: flip n − 1; then flip 2 if the current stack is in S, and flip n otherwise. This visits every stack once. S is given by the recursion above, not by a short formula as in the Big-3 rule.

**What the method needs.** The proof uses that r₂ only touches beads next to the gap, so that its 8-cycles with rₙ act locally. [`../flips_k`](../flips_k/PROOF.md) uses the same idea for the flips n, n − 1, k with any k and all large n. It does not seem to apply when all three flips are long, as in {rₙ, rₙ₋₂, rₙ₋₃}.

## 7. Computer checks

| check | program | range |
|---|---|---|
| Lemma 2 | `check_types.py` | complete (finite) |
| Lemma 4, all parts of I(7) | `tower.py` | complete (finite) |
| I(8), I(9) directly | `tower.py` | not needed for the proof |
| Cycle for n walked in full, marking every stack | `walk.c` | n = 4 to 12 |

    python3 check_types.py
    python3 tower.py 11                      # writes n10.txt and n11.txt
    gcc -O3 -march=native -o walk walk.c
    for n in 4 5 6 7 8 9 10 11; do ./walk $n n$n.txt; done
