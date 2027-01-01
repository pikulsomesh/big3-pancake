# What a pile of stacks costs

For a stack s of n pancakes let d(s) be the least number of prefix flips that sort s. Let b(s) be the number of neighbours in s that are not consecutive numbers. Every flip makes at most one new pair of neighbours, so d(s) ≥ b(s). Call d(s) − b(s) the **waste** of s.

Put stacks on top of each other, the pancakes of each one bigger than those above it. Sorting the parts one after another shows that the pile costs at most the sum of the parts, plus 4 for each part. Can it cost much less? A flip that joins pancakes of two different parts is wasted, but it can be useful for both parts at once.

**Theorem** ([`Sums.lean`](lean/PancakeBounds/Sums.lean)). For every ε > 0 there is a C such that the following holds.

1. **Piles** (`pile_cost`). A pile of k stacks with n pancakes in all wastes at least a third of what its parts waste on their own, up to εn + Ck.
2. **Two stacks** (`atop_cost`). If s has m pancakes and t has n, then 2 d(s on t) ≥ d(s) + b(s) + 2 b(t) − ε(m + n) − C.

Let P₀(n) be the largest d(s) over the stacks of n pancakes without neighbours that are consecutive numbers, so b(s) = n − 1. Clearly P₀(n) ≤ P(n). For n = 2 and 3 there are no such stacks, and Lean sets P₀(n) = 0 for them and for n = 0. This is harmless, since statement 3 says nothing more than P(m + n) ≥ m + n − o(m + n) then.

3. **Two sizes** (`P_add`). P(m + n) ≥ m + n + (P₀(m) − m)/2 − ε(m + n) − C.
4. **The rate** (`liminf_ge`, and `Lstar_le_liminf` from `CopyRate.lean`). liminf P(n)/n ≥ L* ≥ 1 + (limsup P₀(n)/n − 1)/3, where L* is the supremum of the rates of repeated stacks from [`COPY-RATE.md`](COPY-RATE.md). `liminf_ge` is the second inequality, `Lstar_le_liminf` the first.

So if stacks without consecutive neighbours cost (1 + w) n flips for infinitely many n, then P(n) ≥ (1 + w/3 − o(1)) n for all n.

All four follow from one statement about flips in which most pancakes are ignored.

**Theorem** (`free_blanks` in [`BlankMain.lean`](lean/PancakeBounds/BlankMain.lean)). For every ε > 0 there is a C with this property. Take any sequence of flips of a stack of signed pancakes and any set H of its pancakes; call the others blanks. Then the pancakes of H alone can be brought from their order and signs at the start to their order and signs at the end with at most

  (number of flips that have a pancake of H on top before or after) + ε|H| + C (1 + number of stretches of H at the start and at the end)

flips. So flips with a blank on top before and after are free.

## What this does not show

- **It does not settle whether P(n)/n converges.** It only bounds how far the limit inferior can lie below the cost of stacks without consecutive neighbours.
- **P₀ is not P.** By computer P₀(n) = P(n) for n = 4 to 10 (not in Lean). We did not prove that they agree up to o(n).
- **It gives no better number for the lower bound today.** Statement 4 beats the known 13/12 only if limsup P₀(n)/n > 5/4, which is not known. As P₀(n) ≤ P(n) ≤ (4/3 + o(1)) n, it can never give more than 10/9.
- The factors 1/3 and 1/2 are what this proof gives. We do not know whether they are best possible.
- C is not computed.

We found no earlier proof of these statements, but we have not searched the literature thoroughly and do not claim that they are new. The idea of averaging over the orders of independent pieces goes back to the batching lemma of Qin, Sun and Wang ([arXiv 2612.29200](https://arxiv.org/abs/2612.29200)); the proof here is a different one and does not use their lemma.

## What to read to trust the statements

`flips`, `SortsIn` and `P` in `Basic.lean`; `cost` in `Average.lean`; `atop` and `Lstar` in `CopyRate.lean`; `breaks`, `pile` and `P₀` in `Sums.lean`. For `free_blanks`: `Stack` and `SReach` in `FourThirds.lean`, `rv` in `Rows.lean`, and `res`, `dist`, `top`, `Flips`, `Priced`, `price` and `blocks` in `BlankBasic.lean`.

## Proof of `free_blanks`

**1. The gaps between the blanks** (`exists_track`, `BlankTrack.lean`). Cut the stack at its blanks. It becomes a stretch p of H-pancakes on top, then a list of gaps with fixed names; each gap holds a stretch of H-pancakes, perhaps empty. A flip that cuts a gap with contents q r (cut between q and r) turns the gaps above it over, leaves p̄ r in the gap, where the bar means turned over, and puts q̄ on top. If p and q are empty, no contents change. These are the free flips.

**2. Runs** (`exec_run`, `BlankSim.lean`). Between two times with a blank on top, the flips that are not free come in runs. A run only looks at the gaps that it cuts. Put these gaps among any other gaps, in any order that agrees with the real one on the gaps of the run. The same flips then still work and change the contents in the same way. Different orders go to different orders, because turning over everything above a given gap can be undone.

**3. Averages instead of batches** (`mean_many`, `BlankMean.lean`). Let D be a quantity on the signed orders of m slots that one flip changes by at most 1, for example the distance to a fixed order. Let X₁, …, X_q be disjoint sets of at most R slots, and prescribe an order on each. Averaged over i, the mean of D over the orders that agree with the prescribed order on X_i differs from the mean of D over all orders by at most ε, as soon as q ≥ q₀(R, ε). The number m does not matter.

  *Proof.* Let Y be the average over i of (indicator of agreement on X_i)/(its probability). The difference is E[D (Y − 1)]. Events for disjoint sets are independent, so E|Y − 1| is at most a constant over √q. Cut the order into Q blocks of consecutive places and shuffle them with a random signed order. This changes D by at most 3Q. After the shuffle the event for X_i has exactly its probability, unless two slots of X_i are in one block, which has probability at most R²/Q. In that case compare each order with the ones that arise from it by exchanging the slots of X_i among themselves; D changes by at most 6R + 3, and the average of Y − 1 is 0. Here exchanging slots includes turning them over, so that all orders and signs of X_i occur. Choose Q large, then q.

**4. Many classes of runs** (`schedule`, `BlankClass.lean`). Give every run a level, such that two runs with a common gap have different levels, in the order of time. Runs of one level use different gaps. Carry out the levels one after another, and within a level consider all sets of runs already done. By step 3 a run costs, on average, its own flips and ε more. Each level also costs a constant. So on average over all orders of the gaps, the first contents are at most (all flips of the runs) + ε(number of runs) + C(number of levels) further from the goal than the last contents. All sets of runs already done are needed because step 3 speaks about one fixed quantity D for all runs of the level: before a run D is an average over sets of the other runs, and carrying out the run with its flips leads to the same average with this run added.

**5. Few levels** (`exists_marks`, `exists_scale`, `BlankMark.lean`; `run_bound`, `BlankRuns.lean`; `free_blanks`, `BlankMain.lean`). Number the flips that are not free. Remove a few pancakes from H, a small share of |H|:
  - random ones, so that the stretches that a flip touches are short on average;
  - the pancake on top after every R-th flip that is not free, so that no run is longer than R;
  - every pancake that is touched by two flips whose numbers lie in different intervals of length R·bᵍ but in the same interval of length R·bᵍ⁺¹. For one of G scales g this is at most a share 1/G of all touches, since a pancake touched u times is bad at no more than u scales. (This is the idea of Valiant's depth reduction for circuits.)

  A removed pancake costs at most a constant number of flips to put back. For the rest, give a run that starts with flip number j the level ⌊j/(R·bᵍ⁺¹)⌋·R·bᵍ + (j mod R·bᵍ). There are at most (number of flips)/b + R·bᵍ levels, and two runs that use the same contents of a gap are in the right order. A gap that has become empty gets a new name, since empty gaps carry nothing from one run to another.

## Proof of the statements about piles

`SumsCount.lean` and `Sums.lean`. Sort the pile with F flips and give the pancakes any signs. Apply `free_blanks` to each part, with the other parts as blanks: d(part) is at most the number of flips with a pancake of that part on top before or after, up to the error terms. Summed over the parts this counts each flip once, and twice if the top pancake changes its part; let X' be the number of these. When the top changes its part, the flip joins or separates pancakes of two different parts (count the table below the stack as a part). If X flips join different parts, then at most X + k separate them, so X' ≤ 2X + k. At least Σ b(parts) other flips are needed to make the missing consecutive pairs inside the parts. (Lean counts the same flips by the neighbours that are not consecutive and have to be separated.) So X ≤ F − Σ b, and Σ d(parts) ≤ F + 2(F − Σ b) + error terms. This is statement 1. Statement 2 is similar: for s, leave out the flips that join two pancakes of t and bring a pancake of t to the top. Statements 3 and 4 follow with stacks that have no consecutive neighbours.
