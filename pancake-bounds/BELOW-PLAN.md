# Fewer than 4n/3 flips for every large stack: the proof in words, part 2, the plan theorem
**What this is.** The second part of the proof in words of `below_four_thirds`, a theorem that is proved in Lean. [`BELOW.md`](BELOW.md) has the statement and an overview, and part 1, [`BELOW-COUNT.md`](BELOW-COUNT.md), has the count and explains the words. This part shows that a layout of kept singles and blocks can be carried out with n + (number of blocks) + small flips.
In Lean, section 3 is `joining_windows` (`JoiningW.lean`), and the whole theorem is `plan_theorem` (`AdaptBound.lean`). Names in this text refer to the folder `lean/PancakeBounds`. Where the text and Lean differ, Lean counts.

**Who checked it.** A Claude session that had not written it read this text. It found no step that breaks, and its corrections are in. The Lean proof was compiled again from clean copies, and Lean's separate kernel checker accepts it. A session that had no part in the proof read the definitions, the statement and the last step, but not the other Lean proofs line by line. The author of this repository has reviewed the text and the Lean proof; no independent expert or referee has.

## 0. Statement
Letters 1..n, start stack P, p(x) = letter directly above x. Every letter x gets an upper end x^u and a lower end x^d in P. P then consists of the links {x^u, p(x)^d}. The target is 1, 2, .., n; which end of x lies to the left there is free, because the pancakes have no burnt side.
A *layout* cuts 1..n into kept singles and blocks of 2 to 5 consecutive letters; **(A)** between two kept singles there is at least one block. A bounded number of letters per border may be left out of the layout (*defects*), see section 5. Conditions:
- **(K)** if w is an inner letter of a block, p(w) is not a kept single.
- **(X)** no block [e .. g] has kept singles e-1, g+1 with p(g) = e-1 and p(e) = g+1.
- The blocks are divided into *operations* with at most B letters. **(C)** If w is an inner letter of a block of the operation O, the block of p(w) belongs to O too.
- **(O)** each operation can be carried out in every state of the others (section 1).

**(T)** For all B and eps > 0 there is a C with: a stack with such a layout with d defects needs at most n + (number of blocks) + C d + eps n + C flips.

## 1. First half: what an operation does
*Cuts.* The operation O cuts the links below the letters of its blocks. All links below kept singles are kept: F = {x^d, p^-1(x)^u}, x a kept single.
*Contacts.* O joins the letters of each of its blocks [e .. g] to a path e - e+1 - .. - g: the end letters e, g with their lower ends, every inner letter w with both its ends, in one of the two ways. The upper end of w is free for this, because the link above w is the cut below p(w), which O makes too by (C).
*Rows.* (FourThirds.lean: `Row`, `cuts`, `contacts`, `Works`.) A row visits some cuts one after another and joins the output of each visit to the input of the next one. O is a list of rows, each of which works in the state that it meets. `Works` means: for SOME signed order of the pieces of the known links.
So it only gets easier when fewer links are known (`works_mono`), and it only depends on the pieces that the row touches (`works_local`).
*State.* After a set S of other operations has been carried out, the links are: links of P without the cuts of S, plus the contacts of S (`st`, `performAll_eq`: the order does not matter). **(O)** says: for every set S of other operations, each carried out with rows that fit the state it met, O has rows that work one after another in this state.
*The rows of O may be chosen when the state is known.* This is the only difference to the published plan theorem, where the rows are fixed in advance.

*What does not depend on the choice:*
(S1) the cuts of O, and the set F;
(S2) the free ends. An end at a cut of O is free if O does not use it for a contact. These are U(O) = {p^-1(b)^u : b a letter of a block of O, p^-1(b) a kept single or an end letter of a block}. (The lower ends b^d are all used; the upper end of an inner letter is used.) Every row has two free ends, an input (sign -) and an output (sign +). Which end has which sign, and in which row it is, does depend on the choice. But the signs over U(O) always add up to 0.
(S3) the number of rows of O = number of its blocks.
What does depend on it: the direction of the inner letters in the blocks, so the set E of all contacts. Each inner letter still uses both its ends, so the set of ends used by E does not depend on the choice.

*Pieces are short.* Let every K-th link of P be a *wall*: not known, never used. Operations that would cut a wall link are not carried out (*lost*), at most B n/K letters. By (C) an inner letter w of a finished block is a strand of its own (cut above and below). Every other strand of P between cuts has a lower end that is open or belongs to the end letter of one finished block,
and this block joins it to the lower end of one other strand. So every piece of every state consists of at most two strands of P, each between two walls, and of at most 3 inner letters. (In Lean: `Long.Ops.piece_int`, same argument.)
Call O and O' *neighbours* if there are blocks letters x of O, x' of O' between the same two walls, or an operation O'' with letters y, y' such that x and y lie between the same walls, and x' and y' too. This is a fixed symmetric relation, every operation has at most D = (B K)^2 neighbours, and:
**(N)** in every state, if O and O' are not finished and not neighbours, no piece contains a cut of O and a cut of O'.

## 2. Second half: nothing depends on the choice
The second half is made backwards: from the target we cut all links between different blocks and singles, keep E, and make the contacts F. All rows and signs on this side depend only on the layout and on F:
*Contract* every block to a path of two or three letters, so that the target becomes a line of triples x_i y_i z_i: a kept single x followed by a block: x = x_i, block = (y_i, z_i). A block that follows another block directly is a whole triple, with x_i glued to y_i, and x_i sends no arrow. Outside contacts use only the outer ends e^u, g^u of a block, by (K): the contact of the kept single x goes
to p^-1(x)^u, and p^-1(x) is not an inner letter. So a plan for the contracted line gives a plan for the real one, with the same rows: a path of kept links whose inside is never used can be replaced by any other path with the same two ends.
For the contracted line `target_plan` (PlanTarget.lean, PlanGood.lean) gives the rows. Its conditions (`TargetData`): arrows follow P, so they do not run in a cycle (`rank`); different x have different goals (`inj`); beside an x with an arrow both links are cut (`both`, true except at walls);
and `mid_spec`: if x_i < x_j and the contact of x_i goes to the letter x_j - 1 and that of x_j to the letter x_i + 1 (they *face* each other), there is another x with a cut beside it between them. If there are two or more units between x_i and x_j: a kept single or the x of a block that follows a block is between them, with a cut beside it. If there is exactly one block between them, it is
crossed, excluded by (X). So `target_plan` applies. (The theorem divides the triples into operations of bounded size after removing the arrows of at most 2n/K singles (`chop`); this choice depends on the layout only. The links below these singles become walls in P.)
All its operations can be carried out in every order with the same rows (`Flexible`), so this side is fixed: the free ends, which are the same ends as in the first half up to walls and lost operations, their operations, rows, and signs sQ(e) = + or -. They are fixed before any row of the first half is chosen. Only the letters inside the blocks are turned as E says.

## 3. Joining with windows
Published lemma (Lemma 3 of Qin, Sun, Wang; `batching_joiningS`, Joining.lean): if both halves can be done in every order with fixed rows, the sorting takes 2n - |E| - |F| + small flips. Here the rows of the first half are chosen late. New proof, with three extra constants: T windows, J offsets, B as above; T and J depend on B, K, eps only.
**Step 1 (windows).** Every operation O of the first half gets a random window w(O) in {1, .., T}. With positive chance both hold:
 (a) at most 2 N D/T operations (of N) have a neighbour in their own window;
 (b) for every window a: the sum of sQ(e) over all free ends e of operations in window a is at most theta n in absolute value.
 (a): each operation has at most D neighbours. (b): the total sum of sQ over all free ends is small (every row of the second half has one + and one -; lost ends are few), one operation has at most 2B free ends, so the variance of the sum is at most 4 B^2 N; Chebyshev. (`clock`, JoinCount.lean, with J := T, B := 1, k := 0 is this statement.)
 *Operations with a neighbour in their own window are lost:* they are not carried out. All others are *kept*.
**Step 2 (rows).** Window after window, a = 1, .., T: let G_a be the state after ALL kept operations of the windows before a. Every kept operation O with w(O) = a gets rows that work one after another in the state G_a. They exist by (O).
 Now all rows of the first half are known, so E, the signs sP(e) and the position k(e) < B of the row of e in its operation. For lost operations take any rows. The target stack with the links E is known as well.
**Step 3 (offsets).** Window a has the ticks (a-1)(J+B), .., a(J+B) - 1. Every kept operation O gets a random offset s(O) in {0, .., J-1}; its k-th row (k = 0, 1, ..) gets tick (w(O)-1)(J+B) + s(O) + k. So all its rows lie in its own window, always. The operations of the second half get random starts in Z/J' as in the published proof; those that overlap with a neighbour or run over the end are lost there.
 A free end e is *good* if its operation in the first half is kept with s(O) <= J - B, the tick s(O) + k(e) inside its window is at least B and at most J - B, and its operation in the second half is not lost. (The ticks at the two edges of a window are left out, because there some k(e) are missing and the sum below is not small. This costs a share of at most about 4B/J of the ends.) Ends that are not good are not joined, but the rows of kept operations are carried out all the same.
 *Cell* of a good end: (window, s(O) + k(e), tick in the second half, whether sP(e) = sQ(e)). The number of cells is at most 2 T J J'. **In nearly all cells the signs sP cancel up to a small share of n:** fix the window a and the last entry. The sum of sP(e) over the ends with these two entries is (A + A')/2 or (A - A')/2 with A = sum of sP, A' = sum of sQ over the free ends of window a. A = 0 by (S2), A' is small by (b).
 The offsets are independent of all this, so the expected sum of a cell is this sum divided by J J', and the variance is O(n) (the sums of two operations in the first AND two in the second half are independent). (`two_clocks`, with the window as one more label.)
**Step 4 (joins).** In each cell match ends with sP = + with ends with sP = -, in such a way that no short cycles and no old links arise (`exists_joins`, unchanged). In the first half each join leads from the output of a row to the input of a row of the same tick. In the second half too, since sP(e) = sQ(e) for both ends, or for none of them.
**Step 5 (rows of one tick work).** To show (`Sched.works`): at a tick c, in any state that contains at most the links which should be there, every row of tick c that is not done yet works, and two such rows do not touch the same piece. First half: let c lie in window a, let r be a row of tick c, of the kept operation O, w(O) = a. All operations of earlier windows are finished, all rows of their last tick included. So the state is G_a, changed by some
 rows of kept operations of window a. None of them except O itself is a neighbour of O, and they are not neighbours of each other. By (N) in the state G_a the pieces that contain cuts of O contain no cuts of any of them. Rows only change the pieces which they touch. So the pieces of O are as after the earlier rows of O alone, in G_a. There r works by step 2, and the cuts of other rows of tick c are on other pieces. (`sched_works`, JoinPlan.lean: same proof, with "finished operations" replaced by "kept operations of
 earlier windows".) Second half: unchanged (`sched_works`).
**Step 6 (count).** As in the published proof (`batching_joiningS`, from `side_eps` on, which needs only step 5 and the joins): both halves are carried out with the joins as extra contacts, 2n - |E| - |F| + c L + (small share) n flips, L = number of links lost: walls, lost operations, defects. By choice of K, then T, J, J', then n large, L is at most eps n + C d.

**Step 7.** |E| = sum over blocks of (size - 1), |F| = number of kept singles, so |E| + |F| = n - (number of blocks) - d, and 2n - |E| - |F| = n + (number of blocks) + d. QED

## 4. What has to be checked for (O)
Operations: every place (its groups one after another, for every group first the pairs at known ends), every pair and every crossed pair (block [d v s e]) that is not in a place. (C): in every shape the letter above an inner letter is in a block of the same shape: p(m) = q1, p(r1) = q2, .., p(last) = s, p(y) = b, p(z) = a. The last new letter s is an end letter of its pair, or an inner letter of its crossed pair [d v s e]; there p(s) = d, p(v) = e.
Lemma S (part 1, section 2) says: in every state after any set of other finished operations the shape can be made. It uses nothing about the order, and its lists run over all joinings of the open ends, *including open ends that stay open* (walls). So (O) holds.
(O) is asked only for sets S of finished operations. Operations that are half done at the same time are covered by step 5, because they are not neighbours.

## 5. Defects
Left out of the layout: the letters 1 and n, at most 4 letters at each border of two intervals with different phases, such that what is left is kept singles and blocks with a block between any two kept singles on each side. All links at these letters, in P and in the target, count as walls.
