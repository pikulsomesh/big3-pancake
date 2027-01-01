# When does the forest exist after a loop? An exact Tutte-type condition

**Status.** Notes by an AI session, 26 December 2026. Closes the gap named in an earlier sketch. The identity was checked exactly on 20,000 random cases (`check_defect.py`). A second AI session re-derived the identity and the Corollary by hand and found them right; its corrections and its sharper form (section 3a) are included. No independent expert has reviewed it. It does **not** show that a good loop exists.

## 1. Setting

As in ORDER4.md: v even, S a set of λ ≥ 2 points (λ even) that a loop leaves on one cycle, a triple is blocked if it has at least two points in S. Triples are counted in units of m, so every point has total 1. A *failure* is: no forest of (v − λ)/2 unblocked triples after merging S.

By the min-max formula, ORDER4.md (2), there is a failure exactly if there are a partition P with a part Y₀ ⊇ S and connected blocks Q of triples, with n_Q ≥ 3 parts each, containing all triples that touch three parts, with

> v − 2|P| + Σ_Q 2⌊(n_Q − 1)/2⌋ ≤ λ − 4.  (1)

(Conversely (1) bounds the number of triples in a forest, as blocked triples have rank ≤ 1 after contraction.)

For a part Y let k = |Y|, r the number of blocks at Y, and

- q(Y): triples with exactly two points in Y,
- l(Y): triples with one point in Y and the other two together in another part; x(Y) ≤ l(Y) those where that other part is Y₀; y = l − x.

Let par(Q) = 1 for n_Q even and 0 for n_Q odd.

## 2. The identity

> **Proposition.** The left side of (1) equals
>
> |Y₀| − 2 + l(Y₀)
> − Σ_{Q ∌ Y₀} (1 + par Q) − Σ_{Q ∋ Y₀} par Q
> + Σ_{singles w ≠ Y₀} (r(w) − 1 + y(w))
> + Σ_{Y ≠ Y₀, k ≥ 2} (r(Y) + k − 2 − q(Y) + y(Y)).

*Proof.* v − 2|P| is the sum of k − 2 over all parts, which is −1 for a single. A block contributes n_Q − 1 − par Q, and Σ n_Q = Σ_Y r(Y). For Y₀ this gives the first two lines without l(Y₀), as each block at Y₀ gets +1. A triple that touches exactly two parts is counted once in a q and once in an l. So one may add l(Y) − q(Y) at every part. At Y₀ this adds l(Y₀) − q(Y₀), and q(Y₀) = Σ x(Y) over the other parts, so subtract x(Y) there instead. For a single, q = 0. ∎

## 3. What a failure looks like

Terms that can be negative: blocks without Y₀ (−1 or −2), even blocks with Y₀ (−1), singles in no block (−1 + y), and pairs in no block (at least −1/3). Everything else is ≥ 0 for d ≥ 6: a part with k ≥ 2 in some block gives at least k − 1 − q ≥ 1/2, because q ≤ k/2, and q ≤ μ ≤ 1/3 if k = 2. In no block it gives at least −1/3 for k = 2 and at least 0 for k ≥ 3 (k = 3: q ≤ 1; k ≥ 4: q ≤ k/2).

So call these *pieces*, with their *defects*:

| piece B | defect |
|---|---|
| a single w in no block | 1 − y(w) |
| singles of a block without Y₀, n odd | 1 − y(B) |
| the same, n even | 2 − y(B) |
| singles ≠ Y₀ of a block with Y₀, n even | 1 − y(B) |
| a pair in no block | at most 1/3 |

Here blocks are taken to share no singles. If they do, or if they have larger parts, the Proposition gives additional positive terms. Then:

> **(2)** A failure needs a set Y₀ ⊇ S and pieces outside Y₀ with total defect at least |Y₀| − λ + 2.

So with Y₀ = S one nearly closed piece is harmless if its defect is below 2. (An even block without Y₀ and with y = 0 has defect 2 and is a failure alone.) Every further point put into Y₀ must create at least one more unit of defect.

If a single lies in several blocks, y(B) counts it more than once, but (2) stays true, as (r − 1)y ≤ r − 1.

### 3a. Sharper form (second session)

Use the accounting of PROOF.md, section 7, for all blocks without Y₀. Their credits are at least their needs, so they never help a failure. A block with Y₀, j other parts with ≥ 2 points and C as there has value C + j − 1 + shares for n even and C + j + shares ≥ 0 for n odd. So for d ≥ 6 and |Y₀| ≥ 3 a failure needs

> **(3)** Σ over even blocks Q ∋ Y₀ of (1 − C_Q − j_Q − shares) ≥ |Y₀| − λ + 2 + l(Y₀) − q(Y₀).

Here q(Y₀) counts *all* triples with exactly two points in Y₀, also the blocked ones on the loop.

**Corollary (stronger than Theorem L of LOOP.md, for Y₀ = S).** *Let d ≥ 6, |S| ≥ 3 and suppose that no triple has exactly two points in S. Then a failure with Y₀ = S needs at least two even blocks that contain Y₀, each with y < 1.*

*Proof.* Now q(Y₀) = 0, so x = 0 everywhere. A single in no block has l = 1, so its defect is 0. A pair in no block contributes l − q = 2 − 3q ≥ 1 by 2 = 2q + l. A block without Y₀ whose parts are all singles, with set B: |B| ≥ 3, the complement contains S, and all triples that leave B are counted in y or are in other blocks (which gives r − 1 ≥ 1 for a shared single, or positive terms). If the block shares nothing, y(B) ≥ 2 by Lemma 1 of PROOF.md. Blocks that share parts are treated in PROOF.md, section 7, which gives credit ≥ need for every block without Y₀. What remains is a deficit of at most 1 for each even block with Y₀, and it must reach 2. ∎

## 4. What is still missing

A loop in every group for which (2) fails. For |bc| = 5 (so d = 10 if μ = 1/5) the values y are multiples of 1/5, so a piece with positive defect 1 − y has at most 4 triples that lead to neither itself nor Y₀. The tests in LOOP.md, section 5, fit: the missing rank was the number of odd components in 389 of 394 loops.

The plan would be to choose the loop so that one large piece is as large as possible, and to reroute the loop through any other piece, as in Theorem 6 of CONNECTED.md. Unlike there, parity of the loop and points visited twice have to be controlled.
