# Ideas from other areas, ranked

**Status.** A survey by an AI session on 26 December 2026, ordered by how likely each idea is to give a provable new case or a real reduction. Almost every source was read through a page-reading tool that returns summaries, not line by line. Check the exact statement before relying on one. "Computed" and "conjectured" are marked.

## Tested, with a result

1. **Drop the symmetry that the hexagon proof does not need.** *Proved, see [EDGE_TRANSITIVE.md](EDGE_TRANSITIVE.md).* Hamilton paths for two new families of cubic graphs, including Cay(⟨x, c⟩; x, c) with x⁶ = c² = 1 when a parity map exists. Computed: 574 cases, and 5,118 by a second session, no exception.
2. **Lift Hamilton cycles from a quotient.** *Proved, see [QUOTIENT_LIFTS.md](QUOTIENT_LIFTS.md).* Abelian normal subgroups that fix a vertex can always be divided out, and for nilpotent groups the vertex-transitive case reduces to the Cayley case. Based on the November 2026 paper on [prime-power order](https://arxiv.org/pdf/2611.13415). Computed: over 20,000 cases, no exception.

## Worth trying next

3. **All cubic vertex-transitive graphs of girth 6.** *Update: written proof of a Hamilton path for all of them in [GIRTH6.md](GIRTH6.md), checked by a second AI session, no independent expert review; it uses idea 4.* [Potočnik and Vidali](https://arxiv.org/pdf/2005.01635) reduce these to torus maps, truncated triangulations, truncations of 6-valent graphs, and the Desargues graph. Idea 1 handles part of the third type. What is left there: graphs with no symmetric a/b colouring of the hexagons. Computed: nine of them (from PSL(2, p), p = 11, 13, 23) have a Hamilton cycle. Obstacle: no symmetric 2-factor to start from.
4. **One algebraic criterion for all switches.** Linear delta-matroid parity ([Geelen, Iwata, Murota](https://www.math.uwaterloo.ca/~jfgeelen/Publications/deltamatroidparity.pdf), search result only) and [transition matroids](https://arxiv.org/pdf/1307.8097) (search result only) may turn "some choice of switches gives one cycle" into a rank condition that needs no starting 2-factor. This is the natural tool for idea 3. Obstacle: the encoding is not written down, and one still needs a symmetry argument for the min-max formula.
5. **The hard triangulation case.** [Slides by Nedela and Škoviera](https://leemans.dimitri.web.ulb.be/SCDO2016/SCDO-TALKS/Monday/Skoviera-Nedela.pdf) state, without proofs, cycle criteria for truncated triangulations. [Coherent decycling](https://arxiv.org/pdf/2309.11606), Theorem 1.4, gives an induced tree whose complement spans exactly one edge when n ≡ 0 (mod 4). That single edge may fit the toggled walk of [HARD_CASE.md](HARD_CASE.md), section 5.
6. **Uniform expansion for all generators.** [Breuillard and Gamburd](https://arxiv.org/pdf/0911.3022) and [a 2026 paper](https://arxiv.org/pdf/2608.00755) might replace the single triple in [RANDOM_WALKS.md](RANDOM_WALKS.md) by all triples, outside few primes. Obstacle: a random closed walk must also visit distinct points.
7. **Graphs of bounded width.** Structure theorems of DeVos and Mohar, as used in [this paper](https://arxiv.org/pdf/2610.02053), suggest that for each fixed width the question is a finite transfer-matrix check. Conjectured; no uniform theorem would follow.
8. **Switching with 2k-gons, k ≥ 4.** [Girth 7 and signatures](https://arxiv.org/html/2508.19880v1). A switch then joins up to k cycles, and no min-max formula of matroid parity type is available. *Update: a special case with (ab)⁴ = 1 (aba = (bc)^r with |bc| = 2r) is done in Lean, see [KLEIN.md](KLEIN.md) and [ODD_TREES.md](ODD_TREES.md). The case aba ∈ ⟨b, c⟩ with |ab| any power of 2 is also done, see [TWO_POWER.md](TWO_POWER.md), which has a conjecture for (ab)⁴ = 1 in general.*

## Dead ends for cubic graphs

- **Large degree.** Dense limits ([Christofides, Hladký, Máthé](https://arxiv.org/pdf/1008.2193)), degree [n^(1−c)](https://arxiv.org/html/2603.08675v2) and the claimed polylogarithmic bound all need growing degree. They use spare edges to repair a near-cycle, and a cubic graph has none.
- **Spectral Hamiltonicity.** The [theorem for expanders](https://arxiv.org/pdf/2402.06603) needs a large ratio d/λ. For cubic graphs it is at most about 1.06.
- **Longest cycles.** Bounds such as [n^(2/3−ε)](https://arxiv.org/html/2606.09742) in general, and a linear bound in some cases, do not reach n. No way to close the gap is known.
- **Infinite graphs.** Hamilton circles in infinite Cayley graphs are studied, but we found no way to pass to finite quotients.
- **Gray codes.** The gluing of cycle factors there is the same idea as hexagon switching, tied to explicit labels.
- **Parity counting** (Thomason, Alon–Tarsi, group rings). Searched only briefly. No existence theorem for Cayley graphs found; Thomason's argument needs a first Hamilton cycle.
- **Quotient lifting for cubic graphs.** Between consecutive orbits there is usually one matching only, so the lemma behind idea 2 needs a cyclic normal subgroup and a generating voltage. That is the old Factor Group Lemma.

Random Cayley graphs of bounded degree: see [RANDOM_SL2.md](RANDOM_SL2.md) for SL(2, p) and a large constant degree.

Not searched properly: homology obstructions on surfaces, partition-connected hypergraphs.

## The general conjecture, one subgroup at a time

[PEELING.md](PEELING.md): if part of a Cayley graph lies on a subgroup H and is Hamilton-connected and overlaps are large enough, a counterexample gives a smaller one on the cosets of H. *Proved, in Lean.* It leaves generating sets with two elements, sets of three involutions, and some bipartite cases.

[NORMAL_LIFTS.md](NORMAL_LIFTS.md): for (ab)³ = 1 and a normal subgroup N of odd order, a Hamilton cycle of G/N lifts if its alternating hexagons connect the lifted cycles. *Proved, in Lean.* It rests on a tree theorem for triples with a transitive group on an odd number of points. It does not confine a smallest counterexample to nearly simple groups, because the condition is on the cycle and not on N. For N of any order, a short loop of the quotient is enough if points have many neighbours (Theorems 4 to 6, also in Lean).
