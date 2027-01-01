# Use a shortest ring, not one fixed loop

**Status.** A lead with strong computer evidence, by an AI session. Section 2 is proved. The statement in section 3 is a **conjecture**. A second AI session re-derived the three lemmas and found no gap, and it tested the conjecture with its own code. Lemmas 1 to 3 are checked in Lean, in [`lean/ShortRings`](lean/ShortRings/README.md), and the conjecture is stated there, marked unproved. No independent expert has reviewed this. Notation is from [PROOF.md](PROOF.md) and [LOOP.md](LOOP.md): G = ⟨a, b, c⟩ with (ab)³ = 1, X = Cay(G; a, b, c), D = ⟨b, c⟩, points are the cosets gD, d is the degree of the point graph. X is bipartite and |G|/2|bc|, |G|/2|ac| are even. This is the only case with (ab)³ = 1 that is still open.

## 1. The idea

LOOP.md toggles one fixed loop, (abac)ᵏ. It is often long, it can meet triples in two points, and for one group of order 672 it fails. But every short relation of the right parity gives a loop. So take a shortest one.

A **ring** is a relation c s₁ c s₂ ⋯ c s_r = 1 with sᵢ ∈ {a, b, aba}. It enters a hexagon by a c-edge, leaves it at an odd distance, and goes on to the next hexagon. We ask that the r hexagons are different. The loop (abac)ᵏ is the ring with all sᵢ = aba, up to a cyclic shift, and (ac)ˡ is the ring with all sᵢ = a.

*Toggling* a ring gives a new set of edges. Leave out the c-edges of the ring and keep all other c-edges. On each hexagon of the ring the entry and the exit vertex keep both hexagon edges. The other four vertices lie on paths with 0, 2 or 4 vertices between them, so they are matched in a unique way by hexagon edges. Delete these two edges. All other hexagons keep their b-edges (or all keep their a-edges).

## 2. What is proved

**Lemma 1.** Toggling a ring gives a 2-factor of X.

*Proof.* The c-edges of the ring are left out. An entry or exit vertex keeps its two hexagon edges. Each other vertex of a ring hexagon loses one hexagon edge and keeps its c-edge. ∎ (The c-edge at an entry or exit vertex belongs to the ring, so the count is consistent at both of its ends.)

**Lemma 2.** Start from b-edges. If the ring visits λ different points and passes each once, it leaves v − λ + 1 cycles. This is odd exactly when an even number of the sᵢ lie in {a, b}.

*Proof.* Seen from the 2-factor of all b- and c-edges, the ring is a closed walk of steps a·x, x ∈ {b, c}, as in HARD_CASE.md, section 2. A step c·a uses one a-edge, c·aba uses two, and c·b goes around the hexagon the other way and uses three. So λ = #a + 2·#(aba) + 3·#b, which has the parity of #a + #b. The λ cycles become one, and v is even. ∎

If the number of cycles is even, switching a forest of further hexagons cannot end with one cycle, because each switch joins three cycles into one. So the ring must leave an odd number.

**Lemma 3 (all 2-factors).** Let G⁺ be the subgroup of even elements and Λ the directed Cayley graph of G⁺ with generators ab and ac. The 2-factors of X correspond one to one to the sets of disjoint directed cycles of Λ. So X has a Hamilton cycle exactly when toggling some set of disjoint directed cycles of Λ leaves one cycle.

*Proof.* A 2-factor is the complement of a perfect matching M. Compare M with the matching of all a-edges. The two differ in disjoint cycles that alternate between a-edges and edges of M. Go along such a cycle from an even element g by its a-edge to ga, and then by an edge of M to gax with x ∈ {b, c}, which is even. This is a directed cycle of Λ. Conversely a set of disjoint directed cycles of Λ gives disjoint alternating cycles, because ga ≠ ha for g ≠ h, and ga is odd. ∎

So nothing is lost by looking only at such loops, and several disjoint loops at once are allowed.

## 3. The conjecture and the tests

> **Conjecture.** Among the rings with an even number of sᵢ in {a, b} that leave an odd number of cycles, starting from the b-edges or from the a-edges, take those with the fewest steps. For at least one of them, the untouched hexagons contain a forest of triples that joins all cycles into one. So X has a Hamilton cycle. (We assume |bc|, |ac| ≥ 3, as the tests do. That such a ring exists is part of the conjecture. For (abac)ᵏ the count is odd if its points are distinct, by Lemma 2, or if |ac| or |bc| is odd, for one of the two starts, by Theorem J of the project's note ONE_CYCLE.md. If both are even and points repeat, we know no proof.)

`check_short_rings.cpp` tests up to 12 shortest rings in each group. Forests are certified by the rank of a random skew matrix. Different means a different (|G|, |bc|, |ac|, k), k = |abac|.

| | different cases |
|---|---|
| tested, \|G\| up to 5,040 | 339 |
| some shortest ring works | 339 |
| shortest ring has fewer steps than k | 174 |
| \|ac\| and \|bc\| both odd | 49 |

An earlier version of the program gave the same on 343 cases, many of them the same groups. In about nine cases out of ten every ring tried worked. In the others some shortest rings fail, so the choice matters. For example, for |G| = 360, {|bc|, |ac|} = {3, 15}, k = 5, one of the two starting choices works and the other does not.

The second session wrote its own program and ran 578 cases, some repeated between runs. They included PGL(2, q) for q = 7, 11, 19, 23 and PSL(2, q) × ℤ₂ for q = 13, 17, with orders up to 12,144. A shortest ring worked in all of them. In 35 cases some other shortest rings failed.

**The examples listed as stuck in LOOP.md, section 5.**

| \|G\| | \|bc\|, \|ac\| | k | shortest ring | result |
|---|---|---|---|---|
| 120 | 5, 3 | 5 | 4 | 4 of 4 work |
| 192 | 6, 4 | 6 | 4 | 6 of 6 work |
| 672 | 8, 8 | 8 | 6 | 12 of 12 and 16 of 16 work |

    g++ -std=c++17 -O3 -o check_short_rings check_short_rings.cpp
    ./check_short_rings 10 4000 50 23      # degree, max order, seconds, seed

## 4. What a proof needs

1. **Large d.** Theorem H of [EVEN.md](EVEN.md) gives the forest for *any* even set of at most d/12 points. So it is enough to find one ring with distinct points and λ even, λ ≤ d/12. There is no condition on how the points lie. This suggests a theorem of the form "X has a Hamilton cycle if d is large compared with the diameter of Λ". That would replace expansion in [WIDER.md](WIDER.md) by a diameter bound. For PSL(2, p) such bounds are known for *all* generators (Helfgott; from memory, not looked up), so it could remove the exceptional generators of Theorem W4 when |bc| is large.
   *Update.* The parity of λ no longer matters if both letters b and c occur: Theorem 2 of [TWO_POINTS.md](TWO_POINTS.md), proved in Lean. So the obstacle described next is removed for loops with both letters, different points and λ ≤ d/12. Some groups have no loop at all for which the contraction works; see section 5 there.
   *Obstacle.* We know only one loop of the right parity for certain, and it can be long. Short loops generate all loops, but parity does not simply add up when loops cross, so every short loop could have the wrong parity. Another session worked out two patterns that still give one cycle and an even λ, starting from loops of odd length with distinct points except as stated:
   - two loops, disjoint in X, with exactly two common points, using the same letter (b or c) at one of them and different letters at the other;
   - one loop that visits just one point twice, once by a b-edge and once by a c-edge.

   Two loops with exactly one common point also leave one cycle, but λ is then odd, so they do not help. We confirmed all this by a simulation of about 23,500 random patterns; the proof has not been checked. So for large d the open step is to find one of these patterns, or an even loop, with λ ≤ d/12.
2. **Small d.** Here the ring can be long compared with d, and conditions (Z1) and (Z2) of LOOP.md are needed. One would like to say that a triple with exactly two points on a shortest ring is a shortcut, and so cannot occur. This does not work directly: the triple shares a point with a hexagon of the ring, but getting from one to the other around that point takes one step for each hexagon passed, up to about |bc|/2. So the two parts need not be shorter than the ring. The argument would need the triple to lie next to the ring at both points, or another measure of length.
3. **Which shortest ring.** Some fail. We have no rule yet.
