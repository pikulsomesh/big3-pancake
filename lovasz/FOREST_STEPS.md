# Steps towards the forest for the symmetric loop

**Status.** Written proofs by an AI session. A second AI session re-derived them and found one gap, in the corollary of section 1; it is closed here by a stronger assumption. All lemmas and corollaries are also proved in Lean, with nothing assumed and Lemma K by a different argument, see [lean/ForestSteps](lean/ForestSteps/README.md). No independent expert has reviewed them. They do **not** prove the forest. Notation is from [ONE_CYCLE.md](ONE_CYCLE.md) and [LOOP.md](LOOP.md): W is the loop (abac)ᵏ, Z its set of points, U = V∖Z, E = ⟨aba, c⟩ of order 2k. X is bipartite, v even. Throughout, the 2k points of W are distinct. LOOP.md needs

- **(Z1)** no triple has exactly two points in Z;
- **(Z2)** for ∅ ≠ B ⊊ U, the number f(B) of triples that meet both B and U∖B is at least m.

## 1. If |ac| and |bc| are both odd, W does not separate the surface

Glue a disc to each coset of ⟨a, b⟩, ⟨b, c⟩ and ⟨a, c⟩ in X. As X is bipartite this gives a closed *orientable* surface. Put each point gD at the centre of its disc and draw, for each a-edge g–ga, an *arc* from gD to gaD across it. The points and arcs form a map with |G|/2 arcs. Its faces are the triangles g⟨a, b⟩ and the l-gons g⟨a, c⟩, and each arc has a triangle on one side and an l-gon on the other. W becomes the closed curve of the 2k arcs e–ea, e ∈ E. It is simple, as its points are distinct.

**Lemma K.** *If l and m are odd, W does not separate the surface.*

*Proof.* Suppose it does.

*The sides.* Around the point D the arcs belong to 1, c, cb, … in cyclic order, with an l-gon corner between g and gc and a triangle corner between g and gb. The two arcs of W at D belong to 1 and c. So on one side of W there is just one l-gon corner, and on the other all m triangle corners. At aD the arcs of W belong to a and ab. So on one side there is just one triangle corner, and on the other the remaining m − 1. The arc 1–a has its l-gon on the side of the single l-gon corner at D, and its triangle on the side of the single triangle corner at aD. Going on along W, the l-gons at all arcs of W lie on the same side L. So L has no triangle corner at each of the k points tⁱD, and m − 1 triangle corners at each of the k points tⁱaD.

*Counting in L.* Let L have P points, T triangles, Φ l-gons and e arcs, W itself not counted.

- Triangle corners: 3T = mP + k(m − 1).
- Triangle sides: 3T = e, since the triangles at the arcs of W are not in L.
- l-gon sides: lΦ = e + 2k.

As m and l are odd, P ≡ T, e ≡ T and Φ ≡ e (mod 2). So the Euler characteristic

    χ(L) = (P + 2k) − (e + 2k) + T + Φ = P − 2T + Φ

is even. But L is a connected compact orientable surface with one boundary circle, so χ(L) = 1 − 2·genus is odd. ∎

**Corollary.** Let l and m be odd. Suppose that the ring triples tⁱ⟨a, b⟩ are the only triples with more than one point in Z, and that on each l-gon the points outside Z are a nonempty set of consecutive points. Then U is connected, that is, f(B) ≥ 1 for all ∅ ≠ B ⊊ U.

*Proof.* The surface without W is connected. Go from one point of U to another along a path that avoids W and the points of the map. A triangle of the ring has two of its sides on W, so the path can only leave it where it entered, and we can drop that detour. Then each crossed arc has an end in U: an arc with both ends in Z lies on a ring triangle, by assumption. ((Z1) alone is not enough: for |G| = 1080, |bc| = |ac| = 15, k = 3 there are other triples with all three points in Z.) On each face passed the points of U are joined to each other by arcs. ∎

## 2. (Z2) for small sets, and for short loops

Assume (Z1). Let d = 2m/μ be the degree of the point graph; two adjacent points share μ triples.

**Lemma M.** f(B) ≥ m if 1 ≤ |B| ≤ d/2.

*Proof.* Let n = |B|. By (Z1) a triple that meets B and is not counted in f(B) has at least two points in B. Add up the m triples at each point of B, nm in all. A triple with one point in B is counted once and it crosses. A triple with two points in B is counted twice, so it exceeds its share in f(B) by at most 2. A triple with three is counted 3 times and contains 3 pairs. So the excess is at most 2 for each pair in a common triple, and f(B) ≥ nm − 2μ·n(n − 1)/2 = nm(1 − 2(n − 1)/d). This is concave in n, and it equals m for n = 1 and for n = d/2. ∎

**Lemma N.** Suppose (Z2) fails. Let B be a smallest set among those where f is least. Then the translates of B under E are equal or disjoint, and the stabiliser S of B in E has order s > 2d/9 − 1.

*Proof.* f is submodular and f(B) = f(U∖B), so |B| ≤ |U|/2. If eB ≠ B meets B, then B ∪ eB ≠ U, and f(B ∩ eB) + f(B ∪ eB) ≤ 2f(B). So B ∩ eB is a smaller set with the least value, a contradiction. By Lemma M, |B| > d/2. By Lemma 1″ of EVEN.md at least 2dm/9 triples meet B and its complement in V. These are the f(B) ≤ m − 1 triples above and the triples {b, b′, z} with b, b′ ∈ B, z ∈ Z. There are at most k(m − 2) + k(m − 1) triples (fewer if other triples than the ring triples lie inside Z) with exactly one point in Z, and the 2k/s disjoint translates of B have equally many of these, so at most s(2m − 3)/2 each. So 2dm/9 < m + sm. ∎

**Corollary.** If (Z1) holds and 2k ≤ 2d/9 − 1, then (Z2) holds. With Theorem L of LOOP.md (d ≥ 6) X has a Hamilton cycle.

This only improves the constant of EVEN.md, Theorem H (|Z| ≤ d/12), for this loop. It says nothing for long loops.

## 3. What is missing

- Longer loops: exclude sets B with 0 < f(B) < m and a large stabiliser. S acts on the f(B) crossing triples, and a triple has a stabiliser of order at most 6, so s ≤ 6(m − 1) if f(B) > 0. So the open range is 2d/9 − 1 < s < 6m.
- l-gons that W meets in several stretches.
- Loops where (Z1) fails. With l and m odd this includes loops that circle a point. There the other loop has worked in every test.

## 4. Check

`check_separating.cpp` cuts the surface along W and counts the pieces, for random bipartite groups with v even. The table has the loops with distinct points; the same case from two runs is counted once.

| \|bc\| and \|ac\| | one piece | two pieces |
|---|---|---|
| both odd | 148 | 0 |
| one odd | 143 | 7 |
| both even | 506 | 24 |

In all cases with two pieces |bc| = 2, and there W goes around an l-gon.
