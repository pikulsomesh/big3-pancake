# When does switching along loops leave a single cycle?

**Status.** Written proof with a computer check, by an AI session. A second AI session re-derived it, tested it in real groups with its own code and found no gap. Theorem P, the five cases and the Corollary are checked in Lean, in [`lean/LoopSurface`](lean/LoopSurface/README.md), by linear algebra instead of topology. No independent expert has reviewed it yet. It settles the count of cycles for *any* loops, with no symmetry. It does not settle which loops exist, or the forest, so the bipartite case of (ab)³ = 1 stays open.

## 1. Setting

G = ⟨a, b, c⟩ with (ab)³ = 1, D = ⟨b, c⟩, a ∉ D, X = Cay(G; a, b, c) bipartite, v points gD, d the degree of the point graph. F is the 2-factor of all b- and c-edges, one cycle on each point.

A **loop** of length r is a closed walk of r steps, each an a-edge from an even to an odd element and then a b- or c-edge back to an even one, with no vertex repeated. (These are the directed cycles of Λ in [SHORT_RINGS.md](SHORT_RINGS.md).) A step *visits* the point that contains its b- or c-edge, by the letter b or c. Take a family of ℓ loops with no common vertex, r steps in all, and let Z be the set of the λ points they visit. *Toggling* removes the r edges of colour b, c on the loops from F and adds the r a-edges. A point may be visited many times, by the same loop or by different ones.

**The surface S.** Take a disc for each loop, with the loop as its boundary, and a disc for each point of Z, with its cycle of F as boundary. Glue them along the r b- and c-edges of the loops. As no vertex is repeated, two glued edges on a disc are always separated by an edge that is not glued, so S is a surface with boundary. It has Euler characteristic ℓ + λ − r. It is orientable if no point is visited by both letters.

## 2. The count

**Theorem P.** *Toggling leaves on Z exactly as many cycles as S has boundary circles. If S is connected, this is*

> 1 + corank of the intersection form of H₁(S; 𝔽₂), a space of dimension r − λ − ℓ + 1.

*So one cycle is left exactly when S is connected and this form is nondegenerate.*

*Proof.* After gluing, the edges on only one disc are the a-edges of the loops and the edges of F on Z that were not removed. These are the edges of the new 2-factor on Z, and they form the boundary of S. If S is connected with β ≥ 1 boundary circles, the elements of H₁(S; 𝔽₂) that are orthogonal to everything are, by Lefschetz duality, those in the image of H₁(∂S; 𝔽₂). This image has dimension β − 1, as the only relation between the boundary circles is that they add up to 0. Since S has boundary, dim H₁ = 1 − χ(S). ∎

*The form in practice.* Take the graph with a vertex for each disc and an edge for each glued edge. A closed curve x in S that goes once around has x·x = 0 if a neighbourhood is an annulus and 1 if it is a Möbius band. It is a Möbius band exactly when, going around, the number of points that it enters by one letter and leaves by the other is odd.

## 3. Small cases

1. **Distinct points, one loop: always one cycle**, for every length and all letters. Here r = λ, ℓ = 1 and H₁ = 0. No symmetry is needed. (This is [HARD_CASE.md](HARD_CASE.md), section 2.)
2. **One loop, one point visited twice, the others once:** one cycle if that point is visited once by b and once by c, and two cycles if both visits use the same letter. λ = r − 1.
3. **Two loops, each with distinct points, with one common point:** always one cycle, λ = r₁ + r₂ − 1.
4. **The same with two common points:** one cycle if the two loops use *different letters at exactly one* of them, otherwise two cycles. λ = r₁ + r₂ − 2.
5. **If no point is visited by both letters**, S is orientable, the form is alternating and has even rank. So one cycle needs r − λ − ℓ + 1 even.

*Proof.* In 2 and 4, H₁ has dimension 1, and the form is 1 exactly for a Möbius band. In 3, H₁ = 0. ∎

**Wrong parity.** To finish with triples, λ has to be even (v is even). Suppose all short loops have odd length and distinct points. By 3, two of them that meet in *one* point never help, since λ = r₁ + r₂ − 1 is odd. By 4, two of them that meet in *two* points help exactly when the letters differ at one of these. By 2, one loop of odd length also helps if it visits one point twice, by different letters.

**Corollary.** Let v be even. Suppose there is a family of vertex-disjoint loops with S connected, nondegenerate form, λ even and 4 ≤ λ ≤ d/12. Then X has a Hamilton cycle.

*Proof.* One cycle is left on Z. Theorem H of [EVEN.md](EVEN.md) gives a forest of (v − λ)/2 triples after contracting Z. A hexagon with a changed edge has two different points in Z: an added a-edge joins two consecutive visited points, which differ as a ∉ D, and a removed b-edge lies on a hexagon with the a-edges next to it. So the hexagons of the forest are untouched, and switching them joins everything. ∎

## 4. What survives of Theorem J

The proof of Theorem J ([ONE_CYCLE.md](ONE_CYCLE.md)) uses the symmetry of (abac)ᵏ only to compute this count when points repeat. With distinct points nothing of it is needed. With repeated points Theorem P replaces it, and the answer depends on the order and the letters of the visits. There is no statement like "always one cycle if |ac| is odd" for a general loop.

## 5. What is missing

- That a shortest loop with λ even has distinct points or a nondegenerate form. Being shortest does not give this by itself: if two visits are to one point, the two halves of the loop are closed by an element of D, which need not be short.
- For large d: one short family as in the Corollary. If all short loops have odd length, this means finding two that meet in two points as in case 4, or something similar.

## 6. Check

`check_loops.py` builds random families of up to 3 loops on up to 7 points, with random letters, orders and repeated visits, and compares the number of cycles found by walking with 1 + corank. All 20,000 connected families agree; 9,910 of them leave more than one cycle. These are abstract cycles, not taken from groups, so they test the count and not whether such loops exist.

    python3 check_loops.py 1

The second session tested Theorem P in real groups of order up to 8,640: 7.6 million connected families of 1 to 4 loops, all agreeing (groups and families repeat). Cases 1 to 5 held every time. Case 2 with different letters is very rare in groups: one hit against about 50,000 with the same letter. Case 4 with one differing letter occurred about 23,000 times, also with both lengths odd. So for odd lengths, two loops look like the better route.
