# Groups without short extra relations, for all small orders with one of them odd

**Status.** A written proof with computer checks of its tiling facts (section 7), by an AI session. A second AI session re-derived sections 2 to 6 and found no gap. No independent expert has reviewed it. It uses PROOF.md, NONBIPARTITE.md, LOOP.md (Theorem L⁺ and the Proposition of its section 4) and Lemma 8 of SMALL_ORDERS.md, and their notation. The full Lovász conjecture remains open. Theorem R and the first sentence of its Corollary are also proved in Lean, by another argument and with an explicit (large) R: [lean/NoShort](lean/NoShort/README.md).

## 1. Result

Let l, m ≥ 4 be integers, at least one of them odd, and

    Δ = ⟨a, b, c | a² = b² = c² = (ab)³ = (bc)ᵐ = (ac)ˡ = 1⟩.

**Theorem R.** There is a number R = R(l, m) such that the following holds. Let G be a finite quotient of Δ in which every word of length ≤ R that is 1 in G is already 1 in Δ. Then Cay(G; a, b, c) has a Hamilton cycle.

**Corollary.** Let G₁, G₂, … be finite quotients of Δ such that each element ≠ 1 of Δ becomes trivial in only finitely many of them. Then all but finitely many of the Cayley graphs have a Hamilton cycle. This applies to the reductions of Δ ⊂ PGL(2, K), K a number field, modulo the primes of K, of any degree.

For these pairs (l, m) the Corollary contains Theorem S, which needed one order ≥ 7 and the other ≥ 16, and only primes of degree one. No expansion is used. In particular |bc| = 5 is covered, for groups of this kind. R is not explicit here, and for each (l, m) the theorem says nothing about the groups with a shorter relation. Orders equal to 3 are not covered here (ORDER3.md and ORDER3_EVEN.md settle the case where both ab and bc have order 3), nor are l and m both even.

Exchanging a and b exchanges l and m, so **m is odd, m ≥ 5, l ≥ 4**. By NONBIPARTITE.md and PROOF.md we may assume that X is bipartite and v = |G|/2m is even. "R is large" means larger than a bound that depends only on l and m.

*Plan.* We toggle W = (abac)ᵏ of LOOP.md. Near W the group looks like the tiling, although W itself is long. A set B that violates (Z2) with the fewest crossing triples has few neighbours on W, by symmetry. Then its whole boundary is bounded, so B is small, and in the tiling there is no small violating set.

## 2. The loop in the tiling

As 1/3 + 1/l + 1/m < 1, Δ is the reflection group of a hyperbolic triangle F. As in SMALL_ORDERS.md, section 2, points gD and triples g⟨a, b⟩ are the vertices of the incidence graph in the plane; its faces are the cosets of ⟨a, c⟩, with 2l ≥ 8 sides, and two faces share at most one edge. Lemma 8 there: a closed disc made of faces and bounded by a simple cycle is one face, or two of its faces have each at least 2l − 3 ≥ 5 consecutive edges on the boundary. (Its proof needs only 2l ≥ 7.) So every simple cycle has length ≥ 2l.

Write τ for abac in Δ, xᵢ = τⁱD, yᵢ = τⁱaD, Tᵢ = τⁱ⟨a, b⟩ = {xᵢ, yᵢ, xᵢ₊₁} for i ∈ ℤ. Let Z̃ be the subgraph of all these points, the Tᵢ, and their edges: a path …xᵢ Tᵢ xᵢ₊₁… with a leaf yᵢ on each Tᵢ. At xᵢ the edges to Tᵢ₋₁ and Tᵢ are neighbours, with one face Fᵢ between them. Hence:

- Fᵢ contains yᵢ₋₁ Tᵢ₋₁ xᵢ Tᵢ yᵢ, 4 edges;
- Gᵢ, the third face at Tᵢ, contains xᵢ Tᵢ xᵢ₊₁, 2 edges;
- no other two edges of Z̃ that follow each other lie on a common face (m ≥ 5, so at xᵢ the other side has several faces).

So a stretch of Z̃ (a path in it) has at most 4 consecutive edges on a face, and 4 only for the whole path from yᵢ₋₁ to yᵢ. **(1)**

**Lemma 14.** (i) Z̃ is a tree and its points are distinct. (ii) A triple other than the Tᵢ has at most one point in Z̃. (iii) Fᵢ meets Z̃ in exactly three points, Gᵢ in exactly two, and every other face in at most one.

*Proof.* (i) Otherwise a stretch of Z̃ closes up to a simple cycle, with one special corner. If the disc is one face, 2l ≥ 8 consecutive edges lie on it, against (1). Otherwise one of the two faces of Lemma 8 has an arc without the special corner inside, so 5 edges, against (1).

(iii) Let Φ be a face whose intersection with Z̃ is not connected. The boundary of Φ then has r ≥ 2 gaps Q₁, …, Q_r: paths with both ends in Z̃ and nothing else in Z̃. The ends are points, because all edges at Tᵢ are in Z̃, so |Qⱼ| ≥ 2. With the stretch Sⱼ of Z̃ between its ends, Qⱼ bounds a disc Eⱼ.

*Some Eⱼ does not contain Φ.* Otherwise let E₁ have the fewest faces. The inside of Q₂ lies in the interior of E₁. The path S₂ stays in E₁, as Z̃ is a tree: if it left E₁, it would leave and come back at vertices of S₁, and S₁ is the only path of Z̃ between them. So E₂ ⊆ E₁, hence E₂ = E₁. But Q₂ is on the boundary of only one of them, a contradiction.

Take such an Eⱼ. A face in Eⱼ shares at most one edge with Φ, so at most one with Qⱼ. As |Qⱼ| ≥ 2, Eⱼ is not one face. So two faces have arcs of at least 5 edges on the boundary. Such an arc has at most one edge of Qⱼ and hence at least 4 consecutive edges of Sⱼ, at one end of Qⱼ or without an edge of Qⱼ. By (1) these 4 edges are all of Sⱼ, and this cannot be so for both faces.

So Φ ∩ Z̃ is empty or connected: a point, or a path on Φ, and the list before (1) gives the claim.

(ii) Let H be another triple with two points in Z̃. The path Q of length 2 through H and a stretch S bound a disc. If it is one face, S has 2l − 2 ≥ 6 edges on it, against (1). Otherwise take the two arcs of Lemma 8. If one contains both edges of Q, the other has 5 edges in S. If not, each has at least 4 edges in S, and they are disjoint, so S has two different stretches of 4 edges on a face. Both are against (1). ∎

**Lemma 15.** Let B be a finite nonempty set of points not in Z̃. At least m triples meet both B and the points outside B ∪ Z̃.

*Proof.* This number f(B) adds up over the components of B (two points of B are joined when a triple contains both), so let B be connected, n = |B|. By Lemma 14 (ii) a triple that meets B has at most one point in Z̃. Let τ₃ be the number of triples inside B, p of those with two points in B and the third outside B ∪ Z̃, e of those with two points in B and the third in Z̃. Counting the mn incidences,

    f(B) = mn − 3τ₃ − p − 2e ≥ mn − (3/2)·x − e/2,   x = 2τ₃ + p + e.

If n = 1, f(B) = m. Let n ≥ 2. Clearly 2e ≤ mn. Let I be the incidence graph of B and these T = τ₃ + p + e triples. It is connected and plane, with x + T edges, so it has μ = x − n + 1 independent cycles, that is, μ bounded faces.

- If μ = 0, then x = n − 1 and f(B) ≥ (3/4)mn − (3/2)(n − 1), which increases with n and is (3/2)(m − 1) ≥ m at n = 2.
- If μ ≥ 1, each of the μ + 1 faces has a boundary walk of length ≥ 2l. So 2l(μ + 1) ≤ 2(x + T) ≤ 4x = 4(n − 1 + μ), and μ ≤ (2(n − 1) − l)/(l − 2) ≤ n − 3, since the middle term decreases in l and l ≥ 4. So x ≤ 2n − 4 and f(B) ≥ (3/4)mn − 3n + 6. A cycle has at least l points, so n ≥ 4, and f(B) ≥ 3m − 6 ≥ m. ∎

If no triple at B has a point in Z̃, the statement just bounds the number of all triples that meet B and its complement. So every finite nonempty set of points of the tiling has at least m such triples: move it away from Z̃ by an element of Δ.

**Lemma 16.** An element of Δ of even length that commutes with τ is a power of τ.

*Proof.* By Lemma 14 (i) τ has infinite order, so it is hyperbolic (Δ is cocompact). The elements of even length preserve orientation, and those that commute with τ form an infinite cyclic group ⟨τ₀⟩. Choose τ₀ with τ = τ₀ⁿ, n ≥ 1. Suppose n ≥ 2. The reflection aba inverts τ = (aba)c, so it normalises ⟨τ₀⟩ and inverts τ₀. So the elements aba·τ₀ʲ are reflections in lines perpendicular to the axis, half a translation length of τ₀ apart. The mirrors of aba and c are n of these steps apart, so there is a mirror M of Δ strictly between them, and M meets neither. The triangle F has a side on the mirror of c, and aF has a side on the mirror of aba = a·b·a. Mirrors do not cut triangles. So M separates F from aF, which have a side on the mirror of a. So M is the mirror of a, but that meets the mirror of c in a corner of F, a contradiction. ∎

## 3. The loop in G looks like the loop in the tiling

Let t = abac in G and k = |t|. As τ has infinite order, 4k > R. Fix ρ, depending only on l and m, and let R ≥ 4ρ + 8 and R ≥ 2·max(l, m). So |bc| = m and |ac| = l in G.

**Lemma 17.** Suppose tⁱq = tʲq′ in G, where q, q′ are words of length ≤ ρ. Then there is an n with j − i ≡ n (mod k) and q = τⁿq′ in Δ.

*Proof.* p = q q′⁻¹ equals tʲ⁻ⁱ in G. So p commutes with t in G. This is a relation of length ≤ 4ρ + 8, so p commutes with τ in Δ. As X is bipartite and tʲ⁻ⁱ is even, p has even length. By Lemma 16, p = τⁿ in Δ. Then tⁿ = tʲ⁻ⁱ in G. ∎

The ball of radius ρ around tⁱ in G is a copy of the ball around 1 in Δ. Lemma 17 says that in this copy the elements tʲ and tʲa of the loop are exactly the τⁿ and τⁿa. So the points of W seen in the ball are the points of Z̃ and no others, no matter how long W is. With ρ ≥ 2(l + m) + 10 and k ≥ 6, Lemma 14 gives in G:

- the 2k points of W are distinct, the ring triples are the only triples with more than one point in Z, and so (Z1) holds;
- condition (F) of LOOP.md, section 4, holds;
- two points share at most one triple, so d = 2m ≥ 10.

By the Proposition of LOOP.md, section 4 (m odd, v even, X bipartite), U = V∖Z has one component or two, all with an even number of points. If there are two, one of them contains the outside neighbours of all xᵢ and the other those of all yᵢ. The group E = ⟨aba, c⟩ of order 2k permutes the xᵢ and permutes the yᵢ, so it maps each component to itself.

By Theorem L⁺ it remains to show that **f(B) ≥ m for every B ⊂ U that is not a union of components**, where f(B) is the number of triples that meet B and U∖B. For such B there is a component K with ∅ ≠ B ∩ K ≠ K, and f(B) ≥ f(B ∩ K). So let B be a proper nonempty subset of K.

## 4. A violating set has a bounded boundary

Suppose f(B) < m for some component K and ∅ ≠ B ⊊ K. Among these B ⊂ K take those with the least f, and among those a smallest one. Then |B| ≤ |K|/2, as f(K∖B) = f(B). B is connected, because f adds up over components of B. And f(B) ≥ 1, as K is connected.

*Translates.* If e ∈ E and eB ≠ B meets B, then B ∪ eB ≠ K, and f(B ∩ eB) + f(B ∪ eB) ≤ 2f(B). So B ∩ eB is a smaller set with the least value, a contradiction. So the translates of B under E are equal or disjoint.

*Stabiliser.* Let S be the stabiliser of B in E and s its order. S permutes the f(B) ≤ m − 1 crossing triples, and the stabiliser of a triple in G has order 6. So s ≤ 6(m − 1).

*Contact with W.* There are k(m − 2) + k(m − 1) triples with exactly one point in Z. The 2k/s translates of B are disjoint, and E permutes them. So at most s(2m − 3)/2 triples consist of two points of B and one of Z.

So the number of triples that meet B and V∖B is at most (m − 1) + 3(m − 1)(2m − 3) < 6m². **(2)**

## 5. A set with a bounded boundary is small

Let A ⊂ G be the union of the cosets gD in B. Then |A| = 2m|B| ≤ |G|/2, Ab = Ac = A, and |A∖Aa| ≤ 12m² by (2), since a hexagon that is cut has two a-edges leaving A. So |A∖Ah| ≤ 12m²r for every h of length ≤ r.

Let β(r) be the number of elements of G of length ≤ r. As 2|A| ≤ |G|, there is a smallest r with β(r) ≥ 2|A|. For x ∈ A at most |A| of the h of length ≤ r have xh⁻¹ ∈ A. So the average of |A ∩ Ah| over these h is at most |A|²/β(r) ≤ |A|/2. Hence 12m²r ≥ |A|/2 and

> **(3)** β(r − 1) < 2|A| ≤ 48m²r.

Let r₁ = ⌊R/2⌋. For r ≤ r₁, β(r) is the number β_Δ(r) for Δ, which grows exponentially.

- If r − 1 ≤ r₁, (3) says β_Δ(r − 1) < 48m²r. This bounds r, and so |A|, by a number that depends only on l and m.
- If r₁ < r − 1 < 2r₁ + 1, then β_Δ(r₁) ≤ β(r − 1) < 48m²(2r₁ + 2), which is false when R is large.
- If r − 1 ≥ 2r₁ + 1, take a shortest path of length r − 1 that starts at 1 (there is one, as β(r − 1) < |G|). Around every (2r₁ + 1)-st vertex of it, beginning with number r₁, put a ball of radius r₁. These balls are disjoint, and at least r/(4r₁ + 4) of them lie in the ball of radius r − 1. So β_Δ(r₁)·r/(4r₁ + 4) < 48m²r, which is false when R is large.

So **|B| ≤ N** for a number N that depends only on l and m.

## 6. End of the proof

B is connected and has at most N points. Choose ρ in section 3 so large, depending on l, m and N, that B and all triples that meet it lie in a ball of radius ρ around each element of each point of these triples. If one of these triples has a point in Z, that point contains tⁱ or tⁱa for some i, and we use the ball around tⁱ, with ρ enlarged by 1. By section 3 it is a copy of a ball in Δ, with Z̃ in the place of Z. Then Lemma 15 gives f(B) ≥ m. If none has a point in Z, f(B) is the number of all triples that meet B and V∖B, and the remark after Lemma 15 gives f(B) ≥ m. Both contradict f(B) < m.

So the condition of Theorem L⁺ holds, and there is a forest of triples that joins everything after Z is contracted. Toggle W, which leaves one cycle through its distinct points, and switch the forest. This gives a Hamilton cycle. ∎

*Order of choices:* N depends on l, m; ρ on l, m, N; R on all of these.

*Corollary.* Only finitely many elements of Δ have length ≤ R. So all but finitely many Gᵢ satisfy the condition of Theorem R. An element ≠ 1 of Δ ⊂ PGL(2, K) is the class of a matrix that is not scalar, and it becomes scalar modulo only finitely many primes. ∎

## 7. Computer checks

`check_planar.py` builds the tiling from matrices, for (m, l) = (5, 4), (5, 5), (5, 6), (5, 9), (7, 4), (7, 5), (9, 4), (11, 7). In each case it confirms Lemma 14 on a piece of the loop with 30 points, looking at all triples and faces at ten of them, and Lemma 15 for 60 connected sets grown next to the loop, up to 12 points each. The least value of f is always m, for one point. The sets are random, so this is a test and not a proof.

The end result was tested earlier by rank, for all bipartite groups that came up and not only those of this theorem: the loop (abac)ᵏ worked in 835 of 847 cases, and in all 74 with both orders odd (SYMMETRIC_LOOP.md). We have not checked whether the theorem was known before. No group was tested for the condition of Theorem R with a definite R, since R is not explicit.

The second session tested seven pairs, among them (5, 7), (5, 12) and (7, 7), with its own code, `check_planar_second.py`, on patches of 140,000 to 190,000 elements. Lemma 14 held, every even element found that commutes with τ was a power of τ, and searches for sets with small f, up to 29 points, never got below m.

    python3 check_planar.py 5 4 1 60 12

## 8. What is still open

- Groups with a short extra relation. For fixed (l, m) this is not a finite list. The proof fails at three places there: points of W may repeat, (Z1) may fail, and a small set B may meet W in a way that does not occur in the tiling.
- l and m both even. The proof works when U has one component. When it has two, their parity is not known.
- An explicit R: see [EXPLICIT_LENGTH.md](EXPLICIT_LENGTH.md).
