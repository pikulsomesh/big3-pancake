# What is missing for convergence of P(n)/n

P(n) is the largest number of flips that a stack of n pancakes can need. It is known that 13/12 ≤ liminf P(n)/n and limsup P(n)/n ≤ 4/3 (Daniil Shapko; Qin, Sun and Wang). Qin, Sun and Wang leave open whether P(n)/n converges. **It is still open.** This note says what is proved towards it and what is missing. Statements with a Lean name are proved in Lean. The sections "Where the proof loses" and "The real obstacle" are explanations, not proofs.

## The missing inequality

**P(n)/n converges if and only if the following is true** (`P_converges_iff` in [`Converge.lean`](lean/PancakeBounds/Converge.lean)). For every ε > 0 there is a C such that

  k · P(m) ≤ P(km) + ε km + Ck  for all k and m.  (`GroupsAdd`, **open**)

So the question is exactly whether k groups of m pancakes can cost almost as much in one stack as in k separate stacks. The equivalence is Fekete's argument; it only uses that P is monotone and at most 2n.

**What is proved in the same form** (`groups_third`, from `pile_cost` in [`SUMS.md`](SUMS.md)). For every ε > 0 there is a C such that

  k · (P₀(m) + 2m)/3 ≤ P(km) + ε km + Ck  for all k and m.

Here P₀(m) is the worst case over stacks of m pancakes without neighbours that are consecutive numbers (0 if there is no such stack). Two things separate the two lines:

1. **A third of the waste instead of all of it.** Call P(m) − m the waste. The proved line keeps m and a third of the waste. As P(m) ≤ (4/3 + o(1)) m, two thirds of the waste are at most (2/9 + o(1)) m.
2. **P₀ instead of P.** By computer they are equal for m = 4 to 11. That they agree up to o(m) is not proved.

## The same question for copies of one stack

Let d(s) be the least number of flips that sort the stack s, and c(s) the number of flips per copy for many copies of s on top of each other ([`COPY-RATE.md`](COPY-RATE.md)). Let L* be the supremum of c(s)/n over all n ≥ 1 and all stacks s of n pancakes. Then P(n)/n converges to L* if and only if for every ε > 0 some stack s of n ≥ 1 pancakes has c(s) ≥ (limsup P(n)/n − ε) n (`P_tendsto_iff`). It is enough that some nearly worst stacks save almost nothing by being repeated: c(s) ≥ d(s) − εn (`P_tendsto_of_worst`).

Proved for every stack s of n pancakes: 3 c(s) ≥ d(s) + 2 b(s) − εn − C, where b(s) is the number of neighbours that are not consecutive numbers (`rate_ge`).

P(n)/n could also converge to a number above L*. Then copies of a single stack never show the worst case, and another idea is needed.

## Two shortcuts that do not work

- **P(m + n) ≥ P(m) + P(n) is false.** P(6) = 7 and P(11) = 13, but P(17) = 19 (values from [OEIS A058986](https://oeis.org/A058986)). Some error term is needed.
- **Two groups are not enough** if all one knows of the error is that it is o(m + n). The sequence f(n) = n (1.2 + 0.1 sin(ln ln n)) satisfies f(m + n) ≥ f(m) + f(n) − o(m + n), and f(n)/n still moves between 1.1 and 1.3 forever. So one needs any number k of groups at once, as above, or an explicit smaller error for two groups. For example, (m + n)^0.99 would do, by a theorem of de Bruijn and Erdős (1952) on nearly subadditive sequences. In our results ε and C are not linked by a formula, so they give no such error.

These two remarks are not in Lean.

## Where the proof loses

Take a pile of stacks and a shortest way to sort it. Call a flip mixed if it puts a pancake of one part next to a pancake of another part. Such a flip does nothing for the final order, but it can be useful for both parts at once. The proof of `pile_cost` looks at each part alone and pays for every flip that has a pancake of this part on top before or after. A mixed flip is then paid twice, and one more payment can come when the two pancakes are separated again. Three payments give the factor 1/3.

A sharper count should need only two payments. That would give 1/2 in place of 1/3, and P(m + n) ≥ P(m) + n − o(m + n) with P itself. There is a plan for this but no proof. Half of the waste would still be missing.

## The real obstacle

This is a picture that ignores in which order contacts can be made.

Each side of a pancake starts next to one neighbour and has to end next to another one. In between it may be idle, that is, next to something useless. A flip that puts the top pancake t on a pancake c where the two do not belong together makes a useless contact. It can start an idle time for a side of t, which is *put aside*, and for a side of c, which is *covered*. So one useless contact serves one side of each kind.

Take one stack alone. If its sort puts aside a sides and covers b sides, it needs at least max(a, b) useless contacts. In a pile the parts can share. If one part has a > b and another one a < b, then their useless contacts can be fewer than the sum of the two maxima, down to half of all a and b together. So a pile is cheaper than its parts if the parts have sorts that are unbalanced in opposite directions and that would be cheap if useless contacts could be shared, while every balanced sort is expensive.

This is what has to be excluded for at least some nearly worst stacks, or shown to happen for all of them. We know no stack where this saves a fixed share of the flips, and no reason why there is none. By computer, for two stacks s and t with at most 10 pancakes in all, d(s on t) is at most 2 less than d(s) + d(t).

## What to read to trust the Lean statements

`P` in `Basic.lean`, `P₀` in `Sums.lean`, and `GroupsAdd` in `Converge.lean`. `GroupsAdd` is a definition of an open statement; nothing in this folder proves it or assumes it.
