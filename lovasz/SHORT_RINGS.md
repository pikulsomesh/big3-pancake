# Use a shortest ring, not one fixed loop

**Status.** A lead with strong computer evidence, by an AI session. Section 2 is proved. The statement in section 3 is a **conjecture**. Nothing here has been reviewed. Notation is from [PROOF.md](PROOF.md) and [LOOP.md](LOOP.md): G = ⟨a, b, c⟩ with (ab)³ = 1, X = Cay(G; a, b, c), D = ⟨b, c⟩, points are the cosets gD, d is the degree of the point graph. X is bipartite and |G|/2|bc|, |G|/2|ac| are even. This is the only case with (ab)³ = 1 that is still open.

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

> **Conjecture.** Among the rings with an even number of sᵢ in {a, b} that leave an odd number of cycles, starting from the b-edges or from the a-edges, take those with the fewest steps. For at least one of them, the untouched hexagons contain a forest of triples that joins all cycles into one. So X has a Hamilton cycle.

`check_short_rings.cpp` tests up to 12 shortest rings in each group. Forests are certified by the rank of a random skew matrix. Different means a different (|G|, |bc|, |ac|, k), k = |abac|.

| | different cases |
|---|---|
| tested, \|G\| up to 5,040 | 339 |
| some shortest ring works | 339 |
| shortest ring has fewer steps than k | 174 |
| \|ac\| and \|bc\| both odd | 49 |

An earlier version of the program gave the same on 343 cases, many of them the same groups. In about nine cases out of ten every ring tried worked. In the others some shortest rings fail, so the choice matters. For example, for |G| = 360, {|bc|, |ac|} = {3, 15}, k = 5, one of the two starting choices works and the other does not.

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
   *Obstacle.* Every group here has a loop of the right parity, but we only know the long one. Short loops generate all loops, but parity does not simply add up: if two loops cross at a point, the parity of the pair changes. So it can happen that each short loop has the wrong parity and only a crossing pair has the right one. If the two are disjoint in X, both can be toggled together. If more than one cycle is left on Z, these must be joined first.
2. **Small d.** Here the ring can be long compared with d, and conditions (Z1) and (Z2) of LOOP.md are needed. For a shortest ring there is a new tool. A triple with two points on the ring is a shortcut that cuts it into two shorter rings. If the two do not cross, their parities add up, so one of them has the right parity, against the choice. So (Z1) can fail only at crossing shortcuts. This is a sketch, not a proof.
3. **Which shortest ring.** Some fail. We have no rule yet.
