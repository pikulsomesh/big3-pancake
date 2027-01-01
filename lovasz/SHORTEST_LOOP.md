# Which loop to switch: what "shortest" gives and what it does not

**Status.** By an AI session. Sections 2 to 4 are proved here, with a computer check. A second AI session re-derived them and found no gap, taking the cited theorem in section 3 as given. Both sessions read the statement of that theorem only through an automatic page reader, so it should be compared with the papers. All results of sections 2 to 4 are now also proved in Lean, in [lean/ShortestLoop](lean/ShortestLoop/README.md), by a different argument that does not use the cited theorem. No independent expert has reviewed any of this. Section 6 is an outline of an argument with open gaps. The bipartite case of (ab)³ = 1 is **not proved**. This follows [LOOP.md](LOOP.md) and [SHORT_RINGS.md](SHORT_RINGS.md), and uses the notation of [PROOF.md](PROOF.md).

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

For even orders the same count gives a rule too.

**Theorem Q′.** Let X be bipartite, m and l arbitrary. If L and L′ are sets of disjoint loops and L + L′ is the boundary of a set S of faces, then λ(L) + n(L) and λ(L′) + n(L′) differ, mod 2, by the number of faces of S of length 2j with j even.

*Proof.* In the proof above only the last step on faces changes. Now Σj ≡ F + F₂, where F₂ is the number of faces of S with j even. So r ≡ Σλᵢ + F₂. ∎

So with an even order, pushing a loop across one face with j even changes its type. Theorem Q itself fails if l is even: the loop (ac)ˡ bounds one face and has an even number of steps. 

**Corollary (shortening).** Let m, l be odd and let W be a loop with λ(W) even that is shortest among all loops with an even number of steps, for the same starting matching. If L is any set of disjoint loops homologous to W, then λ(L) ≥ λ(W).

*Proof.* λ(L) + n(L) ≡ λ(W) + 1 is odd. So some member of L has an even number of steps, and at least λ(W) of them. ∎

So if W is pushed across a set of faces and the result is again a set of disjoint loops for the same starting matching, it has not become shorter, even if W was cut into several loops. In particular a loop that bounds a set of faces always has odd length, so W does not separate the surface.

## 3. Both orders odd: the parity is a quadratic form

Let m, l be odd. Orient the surface so that a, b, c are in anticlockwise order around even elements, and so in clockwise order around odd ones. For a simple cycle C of X, not only a loop, let

    q(C) = ½·(length of C) + 1 + number of vertices of C whose a-edge leaves C to the left   (mod 2).

**Theorem T.** This defines a quadratic form q on H = H₁(surface; 𝔽₂): q(x + y) = q(x) + q(y) + x·y, where x·y is the intersection number. For a set L of disjoint loops, q([L]) ≡ λ(L) + n(L). The form is invariant under G.

*Proof.* Orient each edge of X from its even to its odd end. Along a face with 2j edges, j edges are run against this orientation, and j is odd. So this is a Kasteleyn orientation K. Along C the number n^K(C) of edges run against K is half the length. Theorem 4.1 of Cimasoni and Reshetikhin (*Dimers on surface graphs and spin structures I*, [math-ph/0608070](https://arxiv.org/abs/math-ph/0608070); also Theorem 2.2 of part II, [arXiv 0704.0273](https://arxiv.org/abs/0704.0273), whose extra boundary term is 0 here) says that for a perfect matching D₀ the formula q(α) = Σ_{i<j} Cᵢ·Cⱼ + Σ (1 + n^K(Cᵢ) + ℓ(Cᵢ)) is a well-defined quadratic form, where the simple closed curves Cᵢ represent α and ℓ counts the edges of D₀ that leave to the left. Take for D₀ all a-edges. In a loop every a-edge at a vertex lies on the loop, so ℓ = 0 and the length is 2λ.

Left multiplication by an even element keeps the parity of elements, the colours and the orientation. An odd element exchanges even and odd elements and reverses the orientation. Then "left" becomes "right". This does not matter: C has an even number of vertices, and those whose a-edge lies on C come in pairs, so the number of a-edges leaving C is even. ∎

**Corollary 1 (loops that cross).** Let L₁, L₂ be loops with an odd number of steps, and L a set of disjoint loops homologous to L₁ + L₂. If L₁·L₂ = 1, some member of L has an even number of steps.

*Proof.* q([L]) = 0 + 0 + 1. ∎

**Corollary 2 (existence).** If the subgroup G⁺ of even elements is not cyclic, then q ≠ 0, and there is a loop with an even number of steps, namely (abac)ᵏ. The number of classes with q = 1 is 2^{g−1}(2^g − 1) or 2^{g−1}(2^g + 1), where g is the genus.

*Proof.* Put t = abac = (ab)(ac). The even vertices of (abac)ᵏ are tⁱ and tⁱab, 0 ≤ i < k. If two of them were equal, ab would be a power of t, and so would ac = (ab)⁻¹t, and G⁺ = ⟨ab, ac⟩ would be cyclic. So the vertices are distinct, λ = 2k is even and q = 1. The count is the standard one by the Arf invariant. ∎

So a loop of the right parity always exists in this case, and about half of all classes have the right parity. What the form does not give is a *short* loop, or one with the forest. Corollary 1 needs a set L of disjoint loops in the class of L₁ + L₂, and we have no bound on its length: if L₁ and L₂ share just one path, their union contains no other loop.

`check_parity_form.py` tests the statements on groups with |G| ≤ 1,100: independence of direction, invariance under faces, the quadratic rule, and the value on loops and on (abac)ᵏ. In four runs, covering 41 different cases (|G|, |bc|, |ac|, k) with both orders odd, 12,450 random tests of each of the first four statements and 78 of the last gave no failure. For Theorem Q′ it checked single faces when an order is even: 40,800 tests, no failure.

    python3 check_parity_form.py 9 1100 60 9        # degree, max order, seconds, seed

## 4. What (Z1) means for a loop

Theorem L of LOOP.md needs distinct points and (Z1): no triple has exactly two points on the loop.

**Lemma R.** Let W be a loop with distinct points that is not a single hexagon, and consider each stretch of W inside one hexagon.

1. The stretch has one or two a-edges.
2. If (Z1) holds and the stretch has one a-edge, the third point of that hexagon is also on W.

*Proof.* A hexagon has three a-edges and three b-edges, and the b-edges lie in its three points. If W used all three a-edges of a hexagon in one stretch, it would leave through the point through which it entered, by another edge of that point, and visit it twice. The two ends of an a-edge lie in different points, since a ∉ D. So a stretch with one a-edge has two of the three points of its hexagon on W, and (Z1) requires the third. ∎

If all stretches have two a-edges, W is (abac)ᵏ up to its starting place. By Lemma R, any other loop with distinct points can satisfy (Z1) only if every stretch with one a-edge has its whole hexagon on W. In the tests of section 5, a shortest loop with distinct points and (Z1) was found in only 53 of 210 cases. So in most cases Theorem L does not apply to a shortest loop. For small d a new criterion is needed that allows blocked triples, as Theorem H of [EVEN.md](EVEN.md) does for large d.

## 5. Tests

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

**What being shortest does not give, with the smallest example found.**

- *Distinct points.* |G| = 120, |bc| = |ac| = 15, k = 10: every shortest loop tried has λ = 10 and repeats a point, for both starting matchings. All of them still have the forest.
- *The forest, for every shortest loop.* |G| = 120, {|bc|, |ac|} = {3, 5}, k = 5: for one starting matching 2 of the 12 shortest loops fail, and these two are the ones with distinct points. For the other starting matching all work.
- *The forest, for some shortest loop.* |G| = 96, |bc| = |ac| = 6, k = 4: the only loop found with λ = 6 fails, for both starting matchings. Here "shortest" counts steps of the loop. If hexagons are counted instead, as in SHORT_RINGS.md, no failure is known. So the measure of length matters when the orders are even.

    g++ -std=c++17 -O3 -o check_shortest_loop check_shortest_loop.cpp
    ./check_shortest_loop 9 3000 100 49        # degree, max order, seconds, seed

## 6. Bad sets B: outline and gaps

Let both orders be odd, W a shortest even loop, and B a set of points outside W with fewer than m crossing triples ((Z2) of LOOP.md fails for B). Let S be the faces on the side of B. Then S is bounded by stretches of W and by curves through the crossing triples. If the curves can be realised as loops, the Corollary says that replacing the stretches of W along B by those curves does not make W shorter. If moreover a curve with fewer than m crossings can be followed in a number of steps bounded in terms of m and l, this would give:

> A bad set B touches a shortest even loop only along stretches whose total length is bounded in terms of |bc| and |ac|.

This would exclude bad sets that run along a long part of the loop, the kind that (abac)ᵏ could not exclude by counting. It is not a proof. The gaps are:

1. The curve has to be replaced by an actual loop, with no repeated vertex and disjoint from the rest of W. We have not shown that this is possible, nor that the number of steps it needs is bounded in terms of m and l.
2. Bad sets with short contact are not excluded. The cut bound of PROOF.md allows them, because triples that meet W can supply the missing crossings.
3. (Z1) usually fails (section 4), so (Z2) is not enough and a criterion with blocked triples is needed.
4. If |ac| or |bc| is even, Theorem Q is not available, and neither is the Corollary. Theorem Q′ is weaker: it needs the number of faces with j even in S.
5. When points repeat, the number of cycles left on them has to be 1. Another session has an exact formula for it.
