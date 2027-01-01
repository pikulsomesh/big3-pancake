# Hexagon graphs with less symmetry

**Status.** A written proof with computer checks, by an AI session. It extends [PROOF.md](PROOF.md) and uses its sections 5 to 7. A second AI session re-derived every step, including the parts of PROOF.md used here, and found no gap, taking the cited theorems as given. No independent expert has reviewed it. The full Lovász conjecture remains open.

## 1. Result

PROOF.md treats Cayley graphs on three involutions a, b, c with (ab)³ = 1. Its argument needs less symmetry than that.

**Theorem F.** Let X be a finite connected simple cubic graph whose edges are properly coloured a, b, c so that every a–b cycle is a hexagon. Suppose a group H of colour-preserving automorphisms is transitive on the b-edges. Then X has a Hamilton path. If the number v of b–c cycles is odd, or the number of a–c cycles is odd, X has a Hamilton cycle.

X need not be vertex-transitive. A colour-preserving automorphism that fixes a vertex is the identity, so H acts semiregularly. If some element of H flips a b-edge, H is regular on vertices and we are back in PROOF.md. Otherwise H has two vertex orbits and is regular on the b-edges, which gives two new families.

**Corollary 1.** Let H = ⟨y, z⟩ be finite with y³ = 1 and 1, y, z distinct. The cubic bipartite graph with vertices (h, 0), (h, 1) and edges (h, 0) – (hs, 1), s ∈ {1, y, z} (a *Haar graph* of H) has a Hamilton path. It has a Hamilton cycle if |H|/|z| or |H|/|y⁻¹z| is odd.

**Corollary 2.** Let G = ⟨x, c⟩ be finite with |x| = 6, c² = 1 ≠ c, and suppose G has a homomorphism onto ℤ₂ with x ↦ 1, c ↦ 0. Then Cay(G; x, c) has a Hamilton path. It has a Hamilton cycle if |G|/(4·|[x, c]|) is odd.

Corollary 2 is a new case of the Lovász path question as far as we know, but see section 4: one closely related paper could not be read in full.

## 2. Proof

Call the b–c cycles **points**, and for each hexagon take the **triple** of points that contain its three b-edges.

*Rotation.* A b-edge lies on one hexagon, so the stabiliser of a hexagon is transitive on its three b-edges. It acts faithfully on the hexagon and keeps colours, so it contains the rotation ρ of order 3.

*The three points are distinct, or v = 1.* If two b-edges of a hexagon lie on one point, applying ρ shows that all three do. By transitivity this holds at every hexagon. Then every a-edge joins vertices of the same point, so X is a single b–c cycle plus chords and is hamiltonian. From now on they are distinct.

*Counting.* All points have the same number m of b-edges. H is transitive on incident pairs (point, triple), because these correspond to b-edges. With ρ, H is also transitive on pairs (triple, two of its points). Let Γ join points that share a triple. Then Γ is connected, regular of some degree d, vertex- and edge-transitive under H, and adjacent points share a constant number μ of triples. So dμ = 2m, as in PROOF.md. What is lost is arc-transitivity.

*Lemma 1 of PROOF.md holds.* Its proof uses that Γ is connected, regular, and vertex- and edge-transitive under a group, and nothing else.

*Small degree, d ≤ 5.* PROOF.md, section 4, used that a point stabiliser is transitive on the d neighbours. Replace this as follows. By edge-transitivity every edge of Γ lies in the same number λ ≥ 1 of triangles. So the graph Λ induced on the neighbours of a point x is λ-regular. Let R be the multigraph on these neighbours with one edge yz for each triple xyz. It is μ-regular and lies inside Λ. If R has no two disjoint edges, its edges form a star or a triangle, which is impossible for a regular multigraph on 4 or 5 vertices. So for d = 4, 5 there are two triples that meet only in x.

- d = 2: Γ is a triangle, v = 3, ν = 1. d = 3: λ = 2, Γ = K₄, ν = 1.
- d = 4, λ = 3: Γ = K₅. d = 4, λ = 2: Λ = C₄ and Γ is the octahedron. Both need ν = 2, which R gives.
- d = 4, λ = 1: every triangle of Γ is a triple, repeated μ times, and Γ is the line graph of a connected simple cubic graph Y whose vertices are the triangles. H is transitive on the vertices of Y. A triangle in Y would give an edge of Γ in two triangles, so Y has girth ≥ 4. The rest is as in PROOF.md: cyclic connectivity equals girth for cubic vertex-transitive graphs, and then Payan and Sakarovitch give ν = ⌊(v − 1)/2⌋.
- d = 5: λ is even. λ = 4: Γ = K₆, ν = 2 from R. λ = 2: Λ = C₅ and Γ is the icosahedron. A regular multigraph supported on a 5-cycle has equal multiplicities, so all 20 faces are triples, and PROOF.md gives ν = 5.

*Large degree, d ≥ 6.* Here μ ≤ m/3. Sections 5 to 7 of PROOF.md use only the min-max formula, the counts above, μ ≤ m/3 and Lemma 1. So they apply without change, and ν = ⌊(v − 1)/2⌋.

*End.* Switching the hexagons of a largest forest leaves one cycle if v is odd and two if v is even. In the second case an edge between the two cycles gives a Hamilton path. The rotations ρ make H transitive on the a-edges too, so a and b can be exchanged. ∎

*Corollary 1.* Give (h, 0) – (h, 1) colour b, (h, 0) – (hy, 1) colour a and (h, 0) – (hz, 1) colour c. Walking along a and b multiplies by y, so a–b cycles are hexagons. H acts by left multiplication, regularly on the b-edges. The b–c cycles have |z| b-edges, so v = |H|/|z|. Exchanging a and b gives |H|/|y⁻¹z|. X is connected because y and z generate H.

*Corollary 2.* Let H be the kernel, of index 2. Colour the edge g – gx with b if g ∈ H and with a otherwise. Every vertex g is on g – gx and gx⁻¹ – g, whose tails lie in different cosets of H, so the colouring is proper. The a–b cycles are the cosets of ⟨x⟩. H preserves colours and is regular on the b-edges. A b–c cycle through g ∈ H runs g, gx, gxc, gxcx⁻¹, gxcx⁻¹c, so it has 2|[x, c]| b-edges, and v = |G|/(4|[x, c]|). Exchanging a and b gives the same number. ∎

## 3. Computer checks

`check_edge_transitive.cpp` takes random groups in S₆ to S₉ (order up to 3,000) for both new families: Corollary 1, and the family H = ⟨y, s, t⟩, y³ = s² = t² = 1, which contains Corollary 2.

| check | cases | result |
|---|---|---|
| ν = ⌊(v − 1)/2⌋, by the rank of a random skew matrix (full rank is a certificate) | 574 | no deficit |
| Hamilton cycle or path found by switching hexagons and walked through the graph, up to 5,760 vertices | 574 | 218 cycles, 356 paths, no failures |

The second session's own code tested 5,118 more colourings, some possibly repeated, with both choices of a and b, and certified ν by an explicit forest each time. An exhaustive search that does not use the proof confirmed 271 graphs with v odd (cycle) and 136 with v even (path), up to 60 vertices.

"Path" means the search ended with two cycles joined by an edge. It does not mean that there is no Hamilton cycle.

    g++ -O3 -o check_edge_transitive check_edge_transitive.cpp
    ./check_edge_transitive 8 3000 45     # degree, max order, seconds

## 4. Scope and prior work

- [Potočnik and Vidali](https://arxiv.org/pdf/2005.01635) classify cubic vertex-transitive graphs of girth 6 (Theorem 1, read through a page summary). Apart from torus maps and the Desargues graph there are two types. In one, every vertex lies on one hexagon. PROOF.md and Theorem F cover the graphs of that type whose hexagons can be coloured a, b consistently with a group transitive on the b-edges.
- **Update:** [GIRTH6.md](GIRTH6.md) gives a written proof of a Hamilton path for these too, checked by a second AI session, no independent expert review.
- **Left open here:** the graphs of that type with no such colouring. Then this method has no symmetric 2-factor to start from, and the cut bound has nothing to act on. A small experiment on nine such graphs, G/⟨t⟩ for G = PSL(2, p), p = 11, 13, 23 (330 to 3,036 vertices), found a Hamilton cycle by hexagon switches every time. That is computed, not proved.
- **To check before calling this new:** Aboomahigir and Nedela, [Cubic Cayley graphs of girth at most six and their hamiltonicity](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/view/1034). We could not open its full text here, so we do not know what it says about one involution and an element of order 6. Searches for Hamilton cycles in Haar graphs returned results for cyclic groups (bicirculants) only.
- The stronger cycle theorems of [CYCLES.md](CYCLES.md) and [HARD_CASE.md](HARD_CASE.md) use the group structure of D = ⟨b, c⟩. We have not tried to extend them.
