# The target side as a game

*The bound below 4n/3 for all stacks is proved elsewhere, by another route: see [`BELOW.md`](BELOW.md). This file describes an earlier attempt; its open statement is not used there.*

**No bound below 4n/3 that holds for all stacks is proved in this part.** The statement that is missing, `LocalGain` (or the weaker `PhaseGain`), is open and may be false.

Proved in Lean: a joining theorem (`attach_joining`), and "if `LocalGain` holds, there are delta > 0 and C with P(n) <= (4/3 - delta) n + C for every n" (`attach_restart`; `phase_restart` is the same for `PhaseGain`). Both open statements are definitions, not axioms.
No `sorry`; axioms propext, Classical.choice, Quot.sound; `leanchecker` accepts the files. We have not checked the literature for the joining theorem.

## The joining theorem
`P` is the start, `Q` the target, both with `n` pancakes and signs. `E` are pairs: links of `Q` that the start side makes. `A` are arrows: links of `P` that may be kept.

- **Start side** (`Start`). For every set `F` of arrows there is a plan that makes `E`, keeps `F` and works in every order. The rows of two or more cuts are the same for all `F` as far as their first input `u` and last output `v` go.
  `lay_start`: the input plan of every layout (`LayIn`, a line of 3t letters, dummies included) is of this kind.
- **Target side** (`Policy`). This side is played from `Q` and read backwards at the end: its rows cut links of `Q`, and the contacts they make are the links of `P` that are kept. The other links of `Q` are divided among agents, at most `B` cuts each. Each agent has one of `H` phases, fixed beforehand. The phases come one after another; **inside a phase the order is uniformly random**.
  At the turn of an agent a policy sees everything done so far. It cuts all links of the agent by rows that work at that moment, and all contacts must be arrows. It may split rows, attach cuts to other rows of the agent and give contacts up.
  No policy that uses the past is worked out in Lean.
  `Policy.of_plan`: every target plan that works in all orders is such a policy, with one phase; its mean is the number of its contacts (`mean_const`).

**Theorem** (`attach_joining : JStatement`). There is a constant `c`, and for all `B, D, H` and `eps > 0` a constant `C`, such that `P` and `Q` are at most

    2n - |E| - M + c (L + 1) + c * defect + eps n + C

flips apart (flips turn the signs too). `M` is the mean number of contacts, `L` bounds the links left out on each side, and `defect` says how unevenly the ends `u` and `v` are divided among the phases. With one phase it is at most the number of pairs with exactly one end at a link that an agent cuts.

*Not covered:* an order that the policy chooses while it plays. Then long chains of agents that wait for each other are possible.
Also dummies: in the layout theorem they are removed by gluing (`glued_joining`). There is no such step for `attach_joining` yet, so here a dummy counts as a pancake.

## How it is proved
1. `ord_mean`: random slots and a random order inside each slot give a uniformly random order.
2. Links are broken at random, independently of the recorded run. An agent is given up if its slot is late, one of its links is broken, or it shares a piece with another agent of its phase and slot. `bad_mean`: few in the mean. This uses that the state at the start of a slot does not depend on the agents in later slots (`Policy.late`).
3. `lockstep`, `Run.classes`: whatever the start ticks in the slots are, the recorded rows of the other agents still work and form a bounded number of classes.
4. Signs. Rows of one cut are turned as needed (`turn_flex`). For the long start rows the start ticks are divided evenly among agents with the same pattern (`offsets`), so that only the surplus of whole slots counts, and this is small in the mean (`slots_mean`).
5. `joining_half` joins both plans (`core`). One choice of slots, order and broken links is as good as the mean (`attach_joining`).

## What is open
`LocalGain` (`AttachRestart.lean`): there is eta > 0, and for every theta > 0 there are B, D, H, D', such that for all `P` and `Q` with `n` pancakes and `c` common links: after at most theta n + D' (c + 1) links of each stack are changed, with free signs in `Q` and perhaps with exchanged roles, there are a start side and a policy with
`|E| + M >= (2/3 + eta) n - D' (c + 1)`, `L <= theta n + D' (c + 1)` and `defect <= theta n + D' (c + 1)`.

`PhaseGain` (`AttachPhase.lean`): for every K >= 0 there is eta > 0, and then for every theta > 0 the same, but with `|E| + M - K * defect >= (2/3 + eta) n - D' (c + 1)` in place of the first and last bounds. So the defect only has to be a small part of the gain.

Neither is known for any eta > 0. Both may be false.

## Files
`AttachDef` (definitions, statement), `AttachCount`, `AttachOffset` (counting), `AttachOrder`, `AttachAgents`, `AttachRun` (order, state, classes), `AttachTurn`, `AttachSign` (signs), `AttachHalf` (joining), `AttachCore`, `AttachJoin` (the theorem), `AttachRestart` (`LocalGain`, `attach_restart`), `AttachPhase` (`PhaseGain`, `phase_restart`), `AttachInput` (examples of both sides).
