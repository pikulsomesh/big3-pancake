# Does a shortest mixed ring leave the untouched hexagons connected?

**Status.** Working notes by an AI session, 26 December 2026. Lemmas 1 and 2 (section 2) are proved in Lean ([`lean/Tutte/Short.lean`](lean/Tutte/Short.lean)). Sections 5 and 6 (Theorem 6) were re-derived by a second AI session, which found one step that needed a repair; it is made here. Section 7 was re-derived by it too, with no gap found and two small additions. No human has reviewed anything here. Theorem 6 and section 7 are proved in Lean, with (κ) and (κ′) and nothing assumed, by a shorter argument ([`lean/Tutte`](lean/Tutte/README.md)). Statement (B) is **not proved**; it held in every test. This is one half of the free switching plan (toggle one ring, then any set of untouched hexagons). The other half, (A), says that a connected and inconsistent system of hexagons can be switched to one cycle.

Setting: X bipartite, (ab)³ = 1, m = |bc|, l = |ac|. A point is a coset of ⟨b, c⟩, and v is the number of points.

> **(B)** Take a ring that is not all a and not all b, with the fewest steps r. After toggling it, the untouched hexagons connect all cycles.

## 1. Rings are directed cycles

Let Q be the digraph with the hexagons as vertices and an arc for each c-edge, from the hexagon of its odd end to the hexagon of its even end. Each hexagon has three arcs in and three out. A hexagon entered at an even vertex e can be left at the odd vertices ea, eb, eaba, that is, at all three. So **a ring is the same as a directed cycle of Q**. The hexagons around a point form a directed m-cycle, a *D-face* (all letters b). The cosets of ⟨a, c⟩ give directed l-cycles, *l-faces* (all letters a). Each arc lies on one face of each kind. "Mixed" means: neither a D-face nor an l-face.

## 2. Rerouting

**Lemma 1.** Let R be a shortest mixed ring and w a point that toggling R does not touch. If w lies on at least two hexagons of R, then r ≤ m.

*Proof.* Let h and h′ be hexagons of R that follow each other on the D-face of w, with u hexagons between them, none on R. Replace the part of R from h to h′ by the path on the D-face. This is again a directed cycle. At h it enters from another point and leaves into w, where w is the point of h that R does not touch. This is the letter aba, so the new ring is mixed. So R has at most u hexagons strictly between h and h′. Add this up once around w. The numbers u + 1 add up to m. The numbers for R add up to a positive multiple of r. So r ≤ m. ∎

**Lemma 2.** If v > 3, toggling R does not cut off a single untouched point w, that is, it is not true that all m hexagons at w are on R.

*Proof.* Otherwise r ≥ m, and r ≤ m by Lemma 1. So R consists of the m hexagons at w, and equality holds everywhere: consecutive hexagons around w are consecutive on R. An untouched point of a hexagon of R means that R has the letter a there. So R leaves h at w₁ab, where w₁ is the odd vertex of h in w, and the next hexagon is entered at w₁c·ab. So abc = cab, and c commutes with ab. Then ⟨ab⟩ is normal of order 3, and v ≤ 3. ∎

## 3. What is missing

- Cut-off sets with more than one point, and sets that contain cycles made by the ring itself.
- *Idea for r > max(l, m).* At each hexagon of R four c-edges are not on R. Go around the faces at these corners: if a face meets R only in one run, the path around the face joins the two c-edges at the corner through untouched hexagons. If this holds at all corners, all c-edges on the left of R are joined, and all on the right. A letter aba in R joins left and right, because a path of the toggled graph crosses there. The tests show that faces with two runs do occur, in about 40% of the rings with r > max(l, m), so this step needs more. Rings without aba also need an argument.
- r ≤ max(l, m). For |ac| = |bc| = 5 these are finitely many relations.

## 4. Tests

`check_connected.cpp` takes random groups and up to 40 shortest mixed rings through one hexagon. "Cases" are different (|G|, m, l, r) within one run; the runs overlap. "Separates" means that the hexagons not on the ring, joined by c-edges, are not connected.

| run | cases | rings with a letter aba | of these separate | rings without aba | of these separate | cases with an aba ring without a chord |
|---|---|---|---|---|---|---|
| any orders, \|G\| ≤ 4,000 | 456 | 3,411 | 0 | 329 | 0 | 420 |
| any orders, \|G\| ≤ 6,000 | 532 | 4,132 | 0 | 372 | 0 | 498 |
| \|bc\| = 5, \|G\| ≤ 9,000 | 25 | 140 | 0 | 5 | 0 | 23 |
| any orders, \|G\| ≤ 3,000 | 223 | 1,319 | 0 | 129 | 0 | 202 |

In every ring tested the untouched hexagons also connected all cycles, which is (B). In no ring with r > m did an untouched point lie on two ring hexagons, as Lemma 1 says.

    g++ -std=c++17 -O3 -o check_connected check_connected.cpp
    ./check_connected 12 6000 50 32      # degree, max order, seconds, seed; optional: only this |bc|

## 5. A sharper target, in the manner of Tutte

> **(B′)** Q has a directed cycle R with at least one letter aba such that Q∖R is connected and R has no chord (an arc between two hexagons of R that is not an arc of R).

**Proposition 3.** (B′) gives all that is needed from the ring: after toggling R, the untouched hexagons connect all cycles, and the cycles cannot be directed so that each untouched hexagon sees its strands go the same way round.

*Proof.* The end of a c-edge at an untouched hexagon and the strand there lie on one cycle. So all cycles that meet an untouched hexagon are connected, as Q∖R is connected. Each cycle meets one: at a ring hexagon the toggled graph has two paths through the four vertices whose c-edges are not on the ring, and without chords these c-edges lead to untouched hexagons. For the second part, replace each such path by one edge. The untouched hexagons with their c-edges form a connected bipartite graph, whose only 2-colouring is the parity. At a letter aba, entered at e, one path joins the c-edges at ea and eb. Both are odd, so the new edge joins two even vertices, and the graph is not bipartite. ∎

So (B′) and statement (A) of the ideas thread together would give a Hamilton cycle for every bipartite X with (ab)³ = 1 where (A) holds. Neither is proved. In some small groups every shortest ring with aba has a chord; there one has to use a longer ring or (B) itself.

**Proposition 4.** Suppose the graph of Q (without directions) has at least 3 neighbours at each vertex. Among all directed cycles with a letter aba, let R be one for which the largest component K of Q∖R has as many hexagons as possible. Then either R satisfies (B′), or there is a directed path P through hexagons not on R and not in K (or P is a chord), from h ∈ R to h′ ∈ R, such that replacing the part of R from h to h′ by P leaves no letter aba. (h = h′ is allowed; then P itself is the new cycle.)

*Proof.* Q is connected and vertex-transitive as an undirected graph, so with at least 3 neighbours it is 3-connected (Watkins; Mader). Suppose (B′) fails and there is no such P. A **bridge** is a component of Q∖R other than K, or a chord. For any path P as above the new cycle R′ has a letter aba. K is connected in Q∖R′. If K were joined to a hexagon strictly between h and h′ on R, that hexagon would be free and the component with K would be larger, against the choice of R. So

> (∗) no hexagon strictly between h and h′ is joined to K.

Let k₁, k₂, …, k_t be the hexagons of R joined to K, in cyclic order. t ≥ 3, as K alone cannot be cut off by two hexagons; here the rest is not empty. Every hexagon has three arcs in and three out, so from any x in a component A ≠ K one can go along arcs until R is reached, and also backwards. (A set with no arc out would have no arc in.) By (∗), a start h in the part [kᵢ, kᵢ₊₁) forces the end h′ into (kᵢ, kᵢ₊₁], for all starts and ends that belong to x. So x has a well-defined label i. An arc from x to y gives both the same label. So a whole bridge has one label i, and it is joined only to hexagons of R from kᵢ to kᵢ₊₁. Let M be the set of hexagons strictly between kᵢ and kᵢ₊₁ on R and of all bridges with label i. If M is not empty, kᵢ and kᵢ₊₁ separate it from K, a contradiction. If M is empty, the bridge is a chord from kᵢ to kᵢ₊₁ beside an arc of R. ∎

*Two small points left out:* chords parallel to an arc of R (two c-edges between the same two hexagons, in the same direction), and groups where a hexagon has fewer than 3 neighbours. Both need a relation with at most four letters a and c together with letters b, and should be settled separately.

## 6. The reroute that loses the last aba

This section uses more symmetry: the group G⁺ of even elements acts on Q, and ab turns a hexagon by a third. So **Q is arc-transitive**. The connectivity of a strongly connected arc-transitive digraph is its degree (Hamidoune; quoted in Hamidoune, Lladó and López, *On vosperian and superconnected vertex-transitive digraphs*, [arXiv 1006.5129](https://arxiv.org/abs/1006.5129), seen only through a page reader). Q is strongly connected, as it is finite with three arcs in and out everywhere. So if the three out-neighbours of a hexagon are different:

> **(κ)** If N is a nonempty set of hexagons and N⁺ the set of hexagons outside N that can be reached from N by one arc, then |N⁺| ≥ 3, unless N ∪ N⁺ is everything.

Theorem 4 of the same paper: let such a digraph have degree d ∉ {1, 2, 4, 6} and at least d + 4 vertices. If no two vertices have the same successors and no two the same predecessors (no **twins**), it is *vosperian*: removing a cutset of at most d vertices leaves exactly two strongly connected components, and one of them is a single vertex. (The introduction and the definition as read through the page reader are worded differently; compare with the paper.) Here d = 3, so if Q has at least 7 hexagons:

> **(κ′)** If there are no twins, |N⁺| = 3 and N ∪ N⁺ misses at least two hexagons, then N is a single hexagon.

**Assumption (S).** Q has no double arc, no directed 2-cycle, no twins, no *triangle* (h → k, h → x, and x → k with letter aba when entered from h) and no *square* (h → j → k and h → x → k, j ≠ x, where both arcs into k have the letter aba). Each of these is a relation with at most six steps, so (S) excludes a finite list of short relations.

**Setting.** R is a directed cycle with a letter aba and K, the largest component of Q∖R, is as large as possible. U is the set of hexagons in neither R nor K. The hexagons of R joined to K are k₁, …, k_t, and segment i is [kᵢ, kᵢ₊₁]. A *path* runs from R to R through U, or is a chord. It is *good* if the rerouted ring has a letter aba, otherwise *bad*. By (∗) a good path stays within one segment. Call a path from h ∈ [kᵢ, kᵢ₊₁) to h′ *crossing* if h′ is not in (h, kᵢ₊₁]. So a path that ends before h in the same segment, or at h itself (a *loop*), is crossing. A crossing path is bad, and after the reroute no letter aba is left on the ring. In particular all letters inside are a or b, and so are the letters of R strictly between its end and its start. If it is not a loop, its first letter, after the entry of R at h, is also a or b.

**Claim 1.** Let h be the last hexagon of its segment [kᵢ, kᵢ₊₁) at which a crossing path starts. Then h is the last hexagon before kᵢ₊₁ on R. If the crossing path goes through U and x is its first hexagon in U, then either the arc with letter aba at x (entered from h) goes directly to kᵢ₊₁, or we have a contradiction.

*Proof.* Let N be the set of hexagons of R strictly between h and kᵢ₊₁ and of all hexagons of U that can be reached from them through U. No crossing path starts there, so everything stays in the segment and N⁺ ⊆ {kᵢ₊₁}. By (κ), N is empty. Now let y be the end of the arc with letter aba at x. A path h, x, y, … is good, so it can end only at kᵢ₊₁, the only hexagon of the segment after h. If y ∈ U, let N be the set of hexagons of U that can be reached from y through U∖{x}. Then N⁺ ⊆ {kᵢ₊₁, x}, against (κ). So y = kᵢ₊₁. ∎

So y = kᵢ₊₁ gives a triangle, which (S) excludes.

**Claim 2.** Suppose there is no triangle. If a crossing path starts at a hexagon h that is not joined to K, and h is the last one in its segment, then h has two crossing chords, with letters a and b, and R has the letter aba at h.

*Proof.* By Claim 1 the crossing path is a chord. Let w be the end of the third arc at h. As h is not joined to K, w is on R or in U. If the third letter is aba, paths through this arc are good and end at kᵢ₊₁. If w ∈ U, the set reached from w has N⁺ ⊆ {kᵢ₊₁, h} (h because of loops), a contradiction, and w = kᵢ₊₁ would be a double arc. So the third letter is a or b and R has aba at h. If w ∈ U, the argument of Claim 1 for x = w gives a triangle or a contradiction. So w is on R, and it is not kᵢ₊₁. So this arc is a crossing chord too. ∎

**Proposition 5.** Suppose there is no triangle and no component of Q∖R has a crossing path. Then Q∖R is connected.

*Proof.* Let A ≠ K be a component. All its paths are good, so A belongs to one segment i. A⁺ ⊆ (kᵢ, kᵢ₊₁], so by (κ) there is a hexagon of R strictly between kᵢ and kᵢ₊₁. Let J be the set of these, and N the set of J, A and all hexagons of U that can be reached from them.

If no crossing path starts in J, N⁺ ⊆ {kᵢ₊₁}, a contradiction. Otherwise let h be the last start of one in J. By Claims 1 and 2 it is the last hexagon before kᵢ₊₁, and R has aba at h. If a crossing path starts at another hexagon of J, let h₂ be the last such. The hexagons of J strictly between h₂ and h, with what they reach, have N⁺ ⊆ {h, kᵢ₊₁}. So there are none, and h₂ is just before h. The two crossing chords of h have different ends. So h₂ lies strictly between one of these ends and h, and the letter of R at h₂ is a or b. The path at h₂ uses the other of these two letters. So the third arc at h₂ has the letter aba, and its paths are good. They can end only at h or kᵢ₊₁. By (κ) the arc goes directly to kᵢ₊₁ (not to h, which would be a double arc). So h₂ → h → kᵢ₊₁ and h₂ → kᵢ₊₁, and R has aba at h. This is a triangle, with x = h. So no crossing path starts in J∖{h}. If J∖{h} is not empty, it has, with what it reaches, N⁺ ⊆ {h, kᵢ₊₁}, a contradiction. So J = {h}, and A⁺ ⊆ {h, kᵢ₊₁}, a contradiction. ∎

**Theorem 6.** Assume (S). Then the ring R chosen above has Q∖R connected. (R exists: (abac)ᵏ has only letters aba.)

*Proof.* By Proposition 5 suppose that a component A ≠ K has a crossing path, from h, with first hexagon x in U. Let j be the last start of a crossing path in the segment [kᵢ, kᵢ₊₁) of h. By Claim 1, j is the last hexagon before kᵢ₊₁, and j ≠ h, as there is no triangle. So j comes after h and is not joined to K. By Claim 2, j has two crossing chords and R has the letter aba at j. Let h₂ be the last start of a crossing path before j. As in Proposition 5, h₂ is just before j, the letter of R at h₂ is a or b, the crossing path at h₂ uses the other of these, and the third arc at h₂ has the letter aba.

If the third arc goes to R, the argument of Proposition 5 gives a contradiction. If it goes to w ∈ U, the set N reached from w has N⁺ ⊆ {j, kᵢ₊₁, h₂}, where h₂ comes from possible loops. By (κ) and (κ′), N = {w}, so w → h₂ → w is a directed 2-cycle, against (S). If it goes into K, h₂ is joined to K, so h₂ = kᵢ = h. Take the crossing path through x, and let y be the end of the arc with letter aba at x. Paths h, x, y, … are good, so they end at j or kᵢ₊₁. If y = j, there is a triangle h → j, h → x → j. If y = kᵢ₊₁, there is a square h → j → kᵢ₊₁, h → x → kᵢ₊₁. If y ∈ U, let N be the set of hexagons of U that can be reached from y through U∖{x}. Then N⁺ ⊆ {j, kᵢ₊₁, x}, so equality holds by (κ), and N = {y} by (κ′), as K and h are outside. So y → x → y is a directed 2-cycle. All this contradicts (S). ∎

*Test by the second session* (`check_connected_second.cpp`): by maximum flow, (κ) held in 87 groups and (κ′) in 40 groups with (S). For about 40,000 pairs of a random separating ring with aba and a component K, in groups with (S) and up to 1,000 hexagons, there was always a reroute that keeps an aba and enlarges K.

## 7. Chords

Assume (S), and let R be as in Theorem 6, so U is empty and Q∖R = K. (If R contains all hexagons, there is no K. That case is left out here.) Let T be the set of hexagons at which R has the letter aba. A chord is good or crossing as in section 6.

**Lemma 7.** *There are no good chords. At a hexagon of R with letter a or b, the arc out with letter aba and the arc in from which R's exit has letter aba both lead to K.*

*Proof.* A good chord lies in a segment, from h to i. It is not beside an arc of R, as there are no double arcs, so it passes over a hexagon not joined to K. By the proof of Proposition 5 (the part about these hexagons does not need a component A) a segment has at most one such hexagon j, and R has aba at j. Then h → j → i and h → i form a triangle. The second statement follows, because these arcs would be good chords. ∎

So every chord h → h′ is crossing, and T ⊆ [h, h′]. In other words: there is no element of T strictly between h′ and h. Let t⁻ be the element of T before t on R (t⁻ = t if |T| = 1). A chord that starts in (t⁻, t] ends in [t⁻, t), or at t if |T| = 1 and it is a loop. So within the *gap* from t⁻ to t, **chords lead backwards**.

*The toggled graph at R.* Let R enter a hexagon at the even vertex e. The arcs out start at ea, eb, eaba, and the arcs in end at e, eab, eba. The four free c-edges are joined in pairs by two paths:

| letter of R | paths |
|---|---|
| a | eb–eab, eaba–eba |
| b | ea–eba, eab–eaba |
| aba | ea–eb, eab–eba |

At a hexagon with letter a or b one of the two paths joins the two arcs of Lemma 7, so it leads to K at both ends. The other joins one arc in and one arc out; passing it in this direction is the letter aba. At t ∈ T one path joins the two other arcs out, and one joins the two other arcs in. So if we leave t by one of these arcs and follow the toggled graph, we go along chords backwards through the gap, always with letter aba, until we reach K or t⁻. If we reach t⁻, call this an **arm** from t to t⁻.

**Lemma 8.** *Any directed cycle of Q with a letter aba whose hexagons all lie on R uses all hexagons of R.*

*Proof.* Let W be such a cycle that misses a hexagon of R. K is connected in Q∖W, so by the choice of R the component of Q∖W with K is not larger than K. So W is also a cycle with the largest possible component, and by Theorem 6 Q∖W is connected. But then it is K together with the missed hexagons, which is larger. Contradiction. ∎

**Proposition 9.** *Let some cycle of the toggled graph not meet K. Then |T| ≥ 2, and for some t this cycle consists of two arms from t to t⁻, while some other gap has no arm.*

*Proof.* The cycle uses only chords. If it passes no element of T, it is a directed cycle of chords with all letters aba. By Lemma 8 it uses all hexagons of R. But T is not empty, and the cycle does not pass it. Contradiction. So it passes some t by the path that joins two arcs out, say. Both sides are arms to t⁻, and there they are joined. So the cycle consists of these two arms. At least one of them has a hexagon inside, since there are no double arcs. Suppose that every gap has an arm. Put one arm of each gap together, in this gap the one with a hexagon g inside. This gives a directed cycle of Q, with letter aba at g. By Lemma 8 it uses all hexagons of R. As it goes backwards in each gap, each of its arcs goes from a hexagon of R to the one before it. Together with the arc of R this is a directed 2-cycle, against (S). So some gap has no arm, and |T| ≥ 2. ∎

**Proposition 10.** *If some gap has no arm, the cycles cannot be directed consistently (as in Proposition 3).*

*Proof.* Let the gap end in t. Leaving t by the two arcs out, we reach K on both sides, along directed paths of chords. So the toggled graph has a path between two even vertices of hexagons of K. K is connected, so this gives an odd cycle in the reduced graph. ∎

If every gap has an arm, the argument of Proposition 9 shows that all arms are single chords t → t⁻ and that the cycle made of them has only letters a and b. Then |T| ≥ 3, since |T| = 1 would give a loop and |T| = 2 a directed 2-cycle.

*Test by the second session* (`check_connected_chords.cpp`): under (S), about 29,000 shortest rings with aba (runs overlap), 743 of them with chords, and about 560 rings of any length in small groups that satisfy only (∗), 227 with chords. No good chord and no cycle as in Proposition 9 occurred. The case that every gap has an arm does occur: for |G| = 1008, 2160 and 8640 with {|bc|, |ac|} = {3, 4}, the only shortest ring with aba through a given arc, up to symmetry, has r = 8, |T| = 4 and an arm in every gap, and Q∖R is connected. These groups are settled by ORDER3 and ORDER4.

## 8. What remains for (B)

1. A cycle of two arms in one gap while another gap has no arm (Proposition 9). Such a cycle is cut off from all untouched hexagons.
2. The case that every gap has an arm. Then the untouched hexagons connect all cycles, but the directions are consistent, and one needs an odd number of cycles.
3. Groups that violate (S). They satisfy one of finitely many relations, on top of (ab)³ = 1, but the groups with a given one need not be finite in number. [SHORT_RELATIONS.md](SHORT_RELATIONS.md) goes through them: three infinite families remain, two of them settled (the second one in [SIX_POINTS.md](SIX_POINTS.md), in Lean except for small point degrees).
4. A ring through all hexagons.
5. R here is not known to be a shortest ring.

In all 9,002 rings with aba tested in section 4, Q∖R was connected, although chords do occur (in 1,397 of them). The untouched hexagons also connected all cycles each time. So we know no example of case 1. Case 2 has examples, all with an order 3 (section 7).
