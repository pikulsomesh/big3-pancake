# Which loop to switch: what "shortest" gives and what it does not

**Status.** By an AI session. Sections 2 and 3 are proved here, with a computer check. A second AI session re-derived them and found no gap. No human has reviewed them. Section 5 is an outline of an argument with open gaps. The bipartite case of (ab)³ = 1 is **not proved**. This follows [LOOP.md](LOOP.md) and [SHORT_RINGS.md](SHORT_RINGS.md), and uses the notation of [PROOF.md](PROOF.md).

## 1. Setting

G = ⟨a, b, c⟩ with (ab)³ = 1, X = Cay(G; a, b, c) is bipartite, m = |bc|, l = |ac|, D = ⟨b, c⟩, and points are the cosets gD.

A **loop** is a closed walk of λ steps, each an a-edge from an even to an odd element and then a b- or c-edge back to an even one, with no vertex repeated. Switching along it replaces its a-edges by its b- and c-edges in the perfect matching of all a-edges, and we look at the complementary 2-factor. If the λ points on the loop are distinct, one cycle is left on them, and a forest of triples can finish only if λ is even. Exchanging a and b gives a second family of loops.

Glue discs to the cosets of ⟨a, b⟩, ⟨b, c⟩, ⟨a, c⟩ in X. This gives a closed orientable surface with faces of lengths 6, 2m and 2l.

## 2. Both orders odd: parity depends only on the homology class

**Theorem Q.** Let X be bipartite and m, l odd. Let L be a set of disjoint loops with λ(L) steps in all and n(L) members. Then λ(L) + n(L) mod 2 depends only on the class of L in the mod 2 homology of the surface.

*Proof.* For a perfect matching M let sgn(M) be the sign of the permutation of the even elements that follows an a-edge and then an edge of M. If M comes from switching along L, a loop of λᵢ steps is a cycle of length λᵢ of this permutation, and the rest is fixed. So sgn(M) = (−1)^{λ(L) + n(L)}.

Let M, M′ come from homologous sets. Then M + M′ is the boundary of a set S of faces. It consists of disjoint cycles that alternate between M and M′, say r of them with 2λ₁, …, 2λ_r edges, and sgn(M)·sgn(M′) = ∏(−1)^{λᵢ − 1}. We show that r ≡ Σλᵢ mod 2.

At each vertex on the boundary exactly two of the three edges are boundary edges. The third edge has S on both sides or on neither, so S does not pinch there. So S is an orientable surface whose boundary consists of these r cycles, and χ(S) ≡ r. Let S have V₀ vertices in its interior, F faces, and E₀ edges that are not boundary edges (they may end on the boundary).

- The M-edge at a boundary vertex is a boundary edge. So M matches the interior vertices among themselves, and V₀ is even.
- Each face has 2j edges with j odd. Adding up, 2F ≡ 2E₀ + 2Σλᵢ mod 4, so F ≡ E₀ + Σλᵢ mod 2.

The boundary has as many vertices as edges, so χ(S) = V₀ − E₀ + F ≡ Σλᵢ. ∎

If l is even this fails: the loop (ac)ˡ bounds one face and has an even number of steps. If m is even the proof does not work, because the faces of length 2m have j even.

**Corollary (shortening).** Let m, l be odd and let W be a loop with λ(W) even that is shortest among all loops with an even number of steps, for the same starting matching. If L is any set of disjoint loops homologous to W, then λ(L) ≥ λ(W).

*Proof.* λ(L) + n(L) ≡ λ(W) + 1 is odd. So some member of L has an even number of steps, and at least λ(W) of them. ∎

So if W is pushed across a set of faces and the result is again a set of disjoint loops for the same starting matching, it has not become shorter, even if W was cut into several loops. In particular a loop that bounds a set of faces always has odd length, so W does not separate the surface.

## 3. What (Z1) means for a loop

Theorem L of LOOP.md needs distinct points and (Z1): no triple has exactly two points on the loop.

**Lemma R.** Let W be a loop with distinct points that is not a single hexagon, and consider each stretch of W inside one hexagon.

1. The stretch has one or two a-edges.
2. If (Z1) holds and the stretch has one a-edge, the third point of that hexagon is also on W.

*Proof.* A hexagon has three a-edges and three b-edges, and the b-edges lie in its three points. If W used all three a-edges of a hexagon in one stretch, it would leave through the point through which it entered, by another edge of that point, and visit it twice. The two ends of an a-edge lie in different points, since a ∉ D. So a stretch with one a-edge has two of the three points of its hexagon on W, and (Z1) requires the third. ∎

If all stretches have two a-edges, W is (abac)ᵏ up to its starting place. By Lemma R, any other loop with distinct points can satisfy (Z1) only if every stretch with one a-edge has its whole hexagon on W. In the tests of section 4, a shortest loop with distinct points and (Z1) was found in only 53 of 210 cases. So in most cases Theorem L does not apply to a shortest loop. For small d a new criterion is needed that allows blocked triples, as Theorem H of [EVEN.md](EVEN.md) does for large d.

## 4. Tests

`check_shortest_loop.cpp` takes random groups of order up to 3,000. "Loop" now means a shortest loop with λ even that leaves an odd number of cycles. Up to 24 were tried for each of the two starting matchings. The forest is certified by the rank of a random skew matrix.

| | all cases | \|ac\|, \|bc\| both odd |
|---|---|---|
| different (\|G\|, {\|bc\|, \|ac\|}, k) | 210 | 36 |
| some shortest loop has the forest | 209 | 36 |
| some shortest loop has distinct points | 187 | 28 |
| some shortest loop has distinct points and the forest | 182 | 28 |
| some shortest loop has distinct points and (Z1) | 53 | 12 |

Theorem Q was tested on groups with both orders odd and |G| ≤ 800, with random simple loops: about 1.3 million repeated visits to a homology class, and never a different parity.

The second session ran its own code for Theorem Q: about 13 million repeated classes with both orders odd, order up to 2,184, and no mismatch. With an even order, mismatches are common. It did not check the table above.

**A lead.** In all 10 of its runs with enough data (orders 120 and 336), λ + n fitted a quadratic form on the homology exactly. If this is proved, with the intersection form as its bilinear part, it also controls the parity of loops that cross. It should follow from the theory of Kasteleyn orientations and spin structures (Cimasoni and Reshetikhin; from memory, not looked up).

**What being shortest does not give, with the smallest example found.**

- *Distinct points.* |G| = 120, |bc| = |ac| = 15, k = 10: every shortest loop tried has λ = 10 and repeats a point, for both starting matchings. All of them still have the forest.
- *The forest, for every shortest loop.* |G| = 120, {|bc|, |ac|} = {3, 5}, k = 5: for one starting matching 2 of the 12 shortest loops fail, and these two are the ones with distinct points. For the other starting matching all work.
- *The forest, for some shortest loop.* |G| = 96, |bc| = |ac| = 6, k = 4: the only loop found with λ = 6 fails, for both starting matchings. Here "shortest" counts steps of the loop. If hexagons are counted instead, as in SHORT_RINGS.md, no failure is known. So the measure of length matters when the orders are even.

    g++ -std=c++17 -O3 -o check_shortest_loop check_shortest_loop.cpp
    ./check_shortest_loop 9 3000 100 49        # degree, max order, seconds, seed

## 5. Bad sets B: outline and gaps

Let both orders be odd, W a shortest even loop, and B a set of points outside W with fewer than m crossing triples ((Z2) of LOOP.md fails for B). Let S be the faces on the side of B. Then S is bounded by stretches of W and by curves through the crossing triples. If the curves can be realised as loops, the Corollary says that replacing the stretches of W along B by those curves does not make W shorter. If moreover a curve with fewer than m crossings can be followed in a number of steps bounded in terms of m and l, this would give:

> A bad set B touches a shortest even loop only along stretches whose total length is bounded in terms of |bc| and |ac|.

This would exclude bad sets that run along a long part of the loop, the kind that (abac)ᵏ could not exclude by counting. It is not a proof. The gaps are:

1. The curve has to be replaced by an actual loop, with no repeated vertex and disjoint from the rest of W. We have not shown that this is possible, nor that the number of steps it needs is bounded in terms of m and l.
2. Bad sets with short contact are not excluded. The cut bound of PROOF.md allows them, because triples that meet W can supply the missing crossings.
3. (Z1) usually fails (section 3), so (Z2) is not enough and a criterion with blocked triples is needed.
4. If |ac| or |bc| is even, Theorem Q is not available, and neither is the Corollary.
5. When points repeat, the number of cycles left on them has to be 1. Another session has an exact formula for it.
