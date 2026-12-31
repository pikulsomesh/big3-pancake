# The target side as a game

**Status.** Proved in Lean: a joining theorem (`attach_joining`) and "if `LocalGain` holds, then the constant is below 4/3" (`attach_restart`). **`LocalGain` is open.** No bound below 4n/3 for all stacks is proved here.
We have not checked the literature for the joining theorem.

## The joining theorem
`P` is the start, `Q` the target, both with `n` pancakes and signs. `E` are pairs: links of `Q` that the start side makes. `A` are arrows: links of `P` that may be kept.

- **Start side** (`Start`). For every set `F` of arrows there is a plan that makes `E`, keeps `F` and works in every order. The rows of two or more cuts are the same for all `F` as far as their first input `u` and last output `v` go.
  `lay_start`: the start side of every layout is of this kind.
- **Target side** (`Policy`). The other links of `Q` are divided among agents, at most `B` cuts each. Each agent has one of `H` phases, fixed beforehand. The phases come one after another; **inside a phase the order is uniformly random**.
  At the turn of an agent a policy sees everything done so far. It cuts all links of the agent by rows that work at that moment, and all contacts must be arrows. It may split rows, attach cuts to other rows of the agent and give contacts up.
  `Policy.of_plan`: every target plan that works in all orders is such a policy.

**Theorem** (`attach_joining : JStatement`). There is a constant `c`, and for all `B, D, H` and `eps > 0` a constant `C`, such that `P` and `Q` are at most

    2n - |E| - M + c (L + 1) + c * defect + eps n + C

flips apart. `M` is the mean number of contacts, `L` bounds the links that both sides leave out, and `defect` says how unevenly the ends `u` and `v` are divided among the phases. With one phase the defect counts only pairs with one end at a link that no agent cuts.

*Not covered:* an order that the policy chooses while it plays. Then long chains of agents that wait for each other are possible.

## How it is proved
1. `ord_mean`: random slots and a random order inside each slot give a uniformly random order.
2. Links are broken at random, independently of the recorded run. An agent is given up if its slot is late, one of its links is broken, or it shares a piece with another agent of its slot. `bad_mean`: few in the mean. This uses that the state at the start of a slot does not depend on the agents in later slots (`Policy.late`).
3. `lockstep`, `Run.classes`: whatever the start ticks in the slots are, the recorded rows of the other agents still work and form a bounded number of classes.
4. Signs. Rows of one cut are turned as needed (`turn_flex`). For the long start rows the start ticks are divided evenly among agents with the same pattern (`offsets`), so that only the surplus of whole slots counts, and this is small in the mean (`slots_mean`).
5. `joining_half` joins both plans (`core`). One choice of slots, order and broken links is as good as the mean (`attach_joining`).

## What is open
`LocalGain` (`AttachRestart.lean`): for all `P` and `Q` with `c` common links, after small changes and perhaps with exchanged roles, there are a start side and a policy with `|E| + M >= (2/3 + eta) n - D' (c + 1)` and small losses.

## Files
`AttachDef` (definitions, statement), `AttachCount`, `AttachOffset` (counting), `AttachOrder`, `AttachAgents`, `AttachRun` (order, state, classes), `AttachTurn`, `AttachSign` (signs), `AttachHalf` (joining), `AttachCore`, `AttachJoin` (the theorem), `AttachRestart` (`LocalGain`, `attach_restart`), `AttachInput` (examples of both sides).
