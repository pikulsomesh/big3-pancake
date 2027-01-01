# A one-sided game for ordinary pancakes (a reduction; the game is open)

*The bound below 4n/3 for all stacks is proved elsewhere, by another route: see [`BELOW.md`](BELOW.md). This file describes an earlier attempt; its open statement is not used there.*

**No bound below 4n/3 for all stacks is proved in this part.** Proved in Lean is a reduction: if a certain game can always be played well enough, then
P(n) <= (4/3 - delta + eps) n + C with delta > 0. That the game can be played that well is open (`GameConjecture`).

Files: `GameSigns.lean`, `Game.lean`. No `sorry`; axioms propext, Classical.choice, Quot.sound; `leanchecker` accepts both.

## The game
P and Q are stacks of n pancakes. The pieces of P are cut and joined in a bounded number of classes, one after another. In a class the rows work and use
different pieces, and a row has at most B cuts. A row with k cuts makes k - 1 links of Q. Every link of P is cut once, apart from
eps n + D links that are given up. The contacts lie within blocks of at most K pancakes of Q, and all but eps n + D neighbours in Q are in one block.

The pancakes of a set S have a fixed sign in Q. S may be any set of pancakes. In the proof each pancake of S stands for two or more that were glued.
The others have no sign: a contact only has to join two neighbours of Q. No link of P may fit Q, for any choice of the free signs.

`Playable delta`: for every eps > 0 there are B, m, K, D such that all P, Q, S can be played with a set E of contacts and

    2n <= |E| + (4/3 - delta + eps)(n + |S|) + D.

For S empty this says: at least (2/3 + delta - eps) n - D contacts, that is a waste (number of rows) of at most (1/3 - delta + eps) n + D.

## Proved
- `upper_of_playable`: `Playable delta` and delta <= 4/3 give P(n) <= (4/3 - delta + eps) n + C for every eps > 0.
- `below_four_thirds`: `GameConjecture` gives a constant below 4/3.
- `read_signs`: links that occur together in a stack and that fit Q one by one fit Q together. So the signs can be read off after the play.
- `glue_free`: a link of P that fits can be glued; n + |S| does not grow.
- `playable_neg`: `Playable (-1/3)`, from the plan behind `burnt_upper_5_3`. So the conditions do not contradict each other. This says nothing about delta > 0.
- `playable_le`: only delta <= 1/4 is possible, by Shapko's bound 13n/12.

The proof of the reduction: glue links that fit, one at a time. When none is left, play, read off the signs of Q, and use `joining_phases`.

## Glued pancakes
A glued pancake counts twice on the right side, since it stands for at least two. This matters. If one asks instead for waste at most (1/3 - delta) times the number of
original pancakes, no delta > 0 is possible: for the blocks -1 -2 3, every pancake a glued pair, the waste is a third of the number of original pancakes (by hand, not in Lean).
But these stacks are easy: they have half as many pancakes to begin with. With the count used here no contact at all is needed as soon as (4/3 - delta)(n + |S|) >= 2n, for delta = 0 when half of
the pancakes are glued.

Computed, not proved: a greedy player on 1,808 repeated blocks with random glued pairs reached 2n - |E| <= 1.22 (n + |S|) every time; the worst ones had no glued pancake.

## Open
- `GameConjecture`. `Playable 0` is open too: the plans of Qin, Sun and Wang split the 2n/3 links between both stacks, here one side has to make them all.
