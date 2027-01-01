# Burnt pancakes: the constant 5/3

**Claim.** For every eps > 0 there is C such that burnt(n) <= (5/3 + eps) n + C for every n.
This improves the constant 27/16 of [`BURNT-27-16.md`](BURNT-27-16.md).

**A better bound is known.** Y. Li, *The diameter and mean distance of the burnt pancake graph* ([Hexagon preprint 2612.10214](https://hexagonmath.org/2612.10214), 28 December 2026)
proves that the worst case for burnt pancakes is 3n/2 + O(n/log n), which is best possible up to the error term. We found
that preprint on 2027-01-01 and did not use it. So 5/3 is not the best known constant. What is below is a separate proof of the
weaker bound, in Lean.

**Proved in Lean** (`burnt_upper_5_3` in `BurntFiveThirds.lean`; no `sorry`; axioms propext, Classical.choice, Quot.sound;
`leanchecker` passes on the ten new files).

P and Q are stacks without a common link (common links are glued first, as in [`BURNT.md`](BURNT.md)). G, H are their links inside blocks of K
pancakes. N is the number of pancakes. All counts are up to O(N/K + 1).

## 1. The idea
Earlier plans consist of operations that can be done in any order. Batching does not need that. It needs a bounded number
of classes, carried out one after another, where the rows of one class work and use different pieces. So the first plan
can go in phases, and every phase can look at the pieces that the phases before it have left.

The first plan cuts all of G and makes a set E of links of H. The second plan only has single cuts. The direction of a single cut is free,
and this freedom balances the signs of the ends that the joining step pairs up (of the single cuts whose two ends
belong to the same pair of classes, half are turned over). The cost is 2N - |E| + o(N)
(`joining_phases` in `BurntPhase.lean`). It remains to show |E| >= (1/3 - eps) N (`phase_plan`).

## 2. The moves
At any time let X be the links of G not cut yet. An end is *alive* if it and its partner in H are both at links of X. At
the start almost all 2N ends are alive. A contact of an end x that is alive with its partner y cuts the links at x and y.
The other ends of these two links and the partners of those die as well, so at most 6 ends die.

In a piece with an end that is alive (turned over if needed) let x be the last alive end that is the upper end of a
pancake. So piece = A | B, where x is the top of B, and B has no other upper end that is alive.
 - y in another piece U | V (turned over so that y is the bottom of U): the result is A, U B, V.
 - y in A, a lower end, A = U | N: the result is U B, N. Here N is not empty, since P and Q have no common link. If y is an upper end, it is U, rv(N) B.
 - y in B: then y is a lower end, B = M | C with y at the bottom of M. The contact would close M to a ring. M has a link in X, since otherwise
   its links and {x, y} would be a ring of links of Q. First cut this link: M = M1 | M2. Then the contact gives
   A, M2 M1, C. The upper ends of M2 and C at the cuts are dead already, so again at most 6 ends die.

(`Rnd.touch`, `Rnd.same`, `Rnd.turn`, `Game.ring`, `Game.move`.)

## 3. Short pieces
The pieces must keep a bounded number of alive ends, or else few pieces could move at the same time. Two single cuts help; each kills at most 4 ends.
 - *Long tail.* If B has at least s alive ends, cut B after its first alive lower end. The part cut off has alive
   lower ends only: it is *mono*. All moves keep mono pieces mono, except for the at most 6 ends that die.
 - *Long piece.* If a piece has more than B0 alive ends, where B0 >= 2c + 3, cut it so that both parts have at least c.

Potential: a |alive| + d |E| + b |alive ends in mono pieces| - sum over pieces of (alive ends - c)^+, with d = 6a + 6b + s + 1.
A contact and a tail cut raise it by at least 1 if b(s - 6) > 4a + 4b, and a cut of a long piece does not lower it if
c >= 4a + 4b (`pot_step`, `Game.step`, `cap_one`). With b = 8t, s = 64t + 22, a = t(8b + s + 1) all terms except a |alive| + 6a |E| are at
most a N/t in total at the end. Also c >= 2K, so at the start, when the pieces have at most K pancakes, the last sum is 0.

## 4. Rounds
In a round choose moves one after another, each on pieces that the round has not used. The extra cuts for rings and the
tail cuts form one class, the contacts a second one. When no more moves are possible, every unused piece with an alive end waits for an end in a used
piece. So if there are at most B0 alive ends in every piece, j moves are found with |alive| <= (2 B0 (B0 + 1) + 6) j (`Sta.round`).
Then long pieces are cut again, in at most 2 B0 classes (`Sta.cap`).

The potential is O(N), so after a bounded number of rounds at most N/t ends are alive (`Sta.rounds`). The length of a piece at most
doubles in a round, so in the end the pieces have bounded length, and the rest of X is cut in a bounded number of classes.
Comparing the potential at both ends gives 6 |E| >= 2N - 2N/t.

## Remarks
 - 1/3 is best possible for a first plan with a second plan of single cuts only: for blocks -1 -2 3 the links of P and Q form
   cycles of three and three, and one cycle allows one contact, if the first plan cuts each link once and makes only links of Q. (By hand, not in Lean.)
 - A computer game with the moves of section 2, without section 3, made 0.42 to 0.44 of the links on random stacks of 600 pancakes, and
   one third for the blocks -1 -2 3 and for -1 -2 ... -n.
 - Not done: links made by both plans, which is needed for anything below 5/3 on this way; an explicit C; a literature check for this constant.
