# Cubic vertex-transitive graphs of girth 6

**Status.** A written proof with computer checks (section 8), by an AI session on 26 December 2026. A second AI session re-derived sections 2 to 7 and found no gap, taking the cited theorems as given. No human has reviewed it. It uses three published results, listed in section 9. The full Lovász conjecture remains open.

## 1. Result

**Theorem 1.** Every connected cubic vertex-transitive graph of girth 6 has a Hamilton path.

[Potočnik and Vidali](https://arxiv.org/html/2005.01635v4), Theorem 1, list these graphs. X is one of:

| type | description | Hamilton path |
|---|---|---|
| (a) | skeleton of a {6,3} map on the torus | section 2, elementary |
| (b) | truncation of an arc-transitive map of type {3, ℓ}, ℓ ≥ 7 | section 2, the method of Glover and Marušič |
| (c) | truncation of a 6-regular graph with respect to an arc-transitive dihedral scheme | **Theorem 2**, sections 3 to 7 |
| (d) | the Desargues graph | known Hamilton cycle |

In type (c) every vertex lies on exactly one 6-cycle. So the 6-cycles form a 2-factor that every automorphism preserves, and it is enough to prove:

**Theorem 2.** Let X be a finite connected cubic graph of girth 6 in which every vertex lies on exactly one 6-cycle, and let a group G of automorphisms be transitive on the vertices. Then X has a Hamilton cycle, or two disjoint cycles that together cover all vertices. In both cases X has a Hamilton path.

Theorem 2 does not need a symmetric a/b colouring of the hexagons and does not need X to be a Cayley graph. For type (c) it also gives the Hamilton paths of [PROOF.md](PROOF.md) by a different argument, without the matroid parity formula.

**Remark (parity).** If X is bipartite, the number of cycles in section 3 has the same parity for all choices: follow each cycle two edges at a time, as a permutation of one colour class; changing one hexagon multiplies it by a 3-cycle, which is even. So a bipartite X of type (c) has a Hamilton cycle as soon as *some* choice gives an odd number of cycles.

## 2. Types (a), (b), (d)

**(a)** X is the hexagonal tiling of the plane divided by a lattice of translations. Take one of its three zigzag directions. The zigzag lines become disjoint cycles C₀, …, C_{r−1} that cover all vertices. Along each cycle the vertices alternate between *left* ones, whose third edge goes to the previous cycle, and *right* ones, whose third edge goes to the next cycle (indices mod r). Start at a left vertex of C₀, go once around and stop at a right neighbour of the start. Its third edge leads to a left vertex of C₁. Repeat up to C_{r−1}. This is a Hamilton path.

**(b)** Let M be the triangulation and Y its dual cubic graph (vertices are the triangles). The vertices of X are the arcs of M. Each lies on one *vertex cycle* of length ℓ ≥ 7 and on two hexagons, namely the triangles on both sides of its edge.

*Y is simple.* Y is edge-transitive, so all edges have the same multiplicity. This rules out loops and double edges. A triple edge gives a map with 2 triangles, hence 6 arcs, against ℓ ≥ 7.

*Y is cyclically 4-edge-connected*, by the following lemma.

**Lemma 0.** In a connected simple cubic edge-transitive graph Y, no set of at most 3 edges separates two parts that both have at least 2 vertices, and no set of at most 2 edges separates Y at all.

*Proof.* Let δ(A) be the number of edges leaving A. If the edge-connectivity k is at most 2, let A be a smallest nonempty set with δ(A) = k. If k = 3, suppose there is A with δ(A) = 3 and |A|, |Aᶜ| ≥ 2, and take a smallest one. In both cases 2|A| ≤ |V(Y)|. Let B ≠ A be an image of A under an automorphism with C = A ∩ B nonempty. We have δ(C) + δ(A∪B) ≤ 2k and δ(A∖B) + δ(B∖A) ≤ 2k, and every term is at least k (note that A ∪ B is not everything, as |(A∪B)ᶜ| ≥ |C|). So C and A∖B are smaller sets with δ = k. For k ≤ 2 this contradicts the choice of A. For k = 3 it does if |C| ≥ 2 or |A∖B| ≥ 2. Otherwise |A| = 2, but then δ(A) ≥ 4. So images of A are equal or disjoint, and an edge leaving A lies inside no image of A. By edge-transitivity no edge lies inside A, so δ(A) = 3|A|. This is at least 3 for k ≤ 2 and at least 6 for k = 3, a contradiction. ∎

*Forests.* By Payan and Sakarovitch there is a set S of vertices of Y with one of these properties (for Y = K₄ take two adjacent vertices, the second case):

- S induces a tree and its complement is independent;
- S induces a tree and its complement spans exactly one edge;
- S induces a forest with two components and its complement is independent.

Take the sum mod 2 of the hexagons in S. Two hexagons of S share an edge exactly when they are adjacent in the forest, so the sum is one cycle for each component. A vertex of X is missed exactly when both hexagons at it are outside S. So in the first case we get a Hamilton cycle, and in the third two disjoint cycles covering X, hence a Hamilton path. In the second case one cycle misses just two vertices u, u′, which are adjacent. The other neighbours of u are on the cycle. Start at u′, go to u, then to the cycle and around it. ∎

**(d)** The Desargues graph is the generalised Petersen graph G(10, 3), whose Hamilton cycle is well known.

## 3. Type (c): set-up

Let X, G be as in Theorem 2, with n hexagons. The edges not on hexagons form a perfect matching; call them **links**, 3n in all. Contracting each hexagon gives a connected 6-regular graph Δ on the hexagons, whose edges are the links. Number the vertices of a hexagon 1, …, 6 in cyclic order.

**The two choices.** A hexagon has two perfect matchings, a = {12, 34, 56} and b = {23, 45, 61}. Choose one in each hexagon, σ ∈ {a, b}ⁿ. The links together with the chosen edges form a 2-factor of X with, say, c(σ) cycles. **We show min c(σ) ≤ 2.** This proves Theorem 2: two cycles covering a connected graph are joined by an edge, which gives a Hamilton path.

**Neighbours.** The stabiliser of a hexagon is transitive on its six vertices, so it contains an element acting on the hexagon as a rotation of order 3. If two links join the hexagons h, k, at distance i on h and j on k, there is a cycle of length i + j + 2, which must be at least 7 as each vertex lies on only one 6-cycle. So one of i, j is 3 and the other is 2 or 3. In the same way no link is a chord of a hexagon.

Group the six links at h by the neighbouring hexagon. The groups have equal size, any two positions in a group are at distance 2 or 3, and the rotation of order 3 permutes the groups. Size 6 would contain distance 1. Size 3 would force the groups {1,3,5}, {2,4,6}, with all distances at h equal to 2, so three positions on k pairwise at distance 3, which is impossible. Size 2 with a pair at distance 2, say {1,3}, is impossible, because the rotation maps it to {3,5} or {5,1}, which overlap it. Hence

> **(1)** either every hexagon has six different neighbours (Δ is simple), or every hexagon has three different neighbours, each joined by the links at an antipodal pair {i, i+3} (**doubled case**).

The doubled case is done in section 7. Sections 4 to 6 hold in both cases.

## 4. Linear algebra

Let K = GF(2). For one hexagon let E = K⁶ with the form ⟨f, g⟩ = Σ fᵢgᵢ, let **1** be the all-one vector, and V₀ = **1**^⊥/**1**, a 4-dimensional space on which the form is alternating and nondegenerate. For w = (p, q, r) in the 2-dimensional space S = K³/⟨(1,1,1)⟩ put

    a(w) = (p, p, q, q, r, r),    b(w) = (q, r, r, p, p, q).

With [w, w′] the determinant form on S, one computes ⟨a(w), a(w′)⟩ = ⟨b(w), b(w′)⟩ = 0 and ⟨a(w), b(w′)⟩ = [w, w′]. For t in the projective line over an extension field F let s_t(w) = t·a(w) + b(w), with s_∞ = a, and L(t) = { s_t(w) : w ∈ S_F } ⊂ V₀. Then

> **(2)** ⟨s_t(w), s_{t′}(w′)⟩ = (t + t′)·[w, w′].

L(t) is Lagrangian (equal to its own orthogonal). Its preimage in F⁶ is 3-dimensional; for t = ∞ it is {f : f₁=f₂, f₃=f₄, f₅=f₆} and for t = 0 it is {f : f₂=f₃, f₄=f₅, f₆=f₁}, the functions constant on the edges of a, respectively b.

*Symmetry.* The rotation i → i+1 maps a(w) to b(w̃) and b(w) to a(w̃), where w̃ is w with p, q, r cyclically permuted. Reflections act similarly. So the symmetries of the hexagon map L(t) to L(t) or L(1/t), and act on the direction w ∈ P(S) separately from t. A rotation of order 3 permutes the three points p=q, q=r, r=p of P¹(GF(2)) cyclically. So

> **(3)** a rotation of order 3 has no fixed point on P(S) over GF(2).

**All hexagons.** Let V = ⊕ V_h, one copy of V₀ for each hexagon. Let Λ ⊂ V be the image of the functions f on links with Σf = 0 at each hexagon. Λ is isotropic, since each link has two ends, and its dimension is 2n: this is the cycle space of the connected graph Δ, of dimension 3n − n + 1, modulo constants. So Λ is Lagrangian. For t = (t_h) let L(t) = ⊕ L_h(t_h), and

    N(t) = { functions f on links whose restriction to each hexagon h lies in the preimage of L_h(t_h) }.

Constants lie in N(t), and N(t)/constants = Λ ∩ L(t). If all t_h ∈ {0, ∞}, N(t) consists of the functions constant on the cycles of σ, so dim N(t) = c(σ).

**Reduction.** For a set H of hexagons and fixed t outside H, let R_H ⊂ V_H be the set of restrictions to H of the elements of Λ that satisfy the conditions L_k(t_k) for k ∉ H. This is symplectic reduction, so R_H is Lagrangian in V_H. It does not depend on t_h, h ∈ H.

**Lemma 1.** Let R ⊂ V₀ be Lagrangian over a field F ⊇ K. If R meets L(t) and L(t′) nontrivially for two values t ≠ t′, then R = { s_τ(w) : τ } for one direction w (write R = P(w)), and R meets every L(τ) in exactly a line.

*Proof.* Let s_t(w), s_{t′}(w′) ∈ R be nonzero. By (2), [w, w′] = 0, so w and w′ are proportional, and the two vectors span P(w), which has dimension 2. ∎

**Lemma 2.** For every t over every extension field there is σ with c(σ) ≤ dim N(t).

*Proof.* Change the coordinates to 0 or ∞ one at a time. With the others fixed, dim N(t) = const + dim(R_h ∩ L_h(t_h)). If this intersection is 0, Lemma 1 says that one of the values 0, ∞ also gives 0. If it is a line, one of 0, ∞ gives dimension at most 1, because L(0) ∩ L(∞) = 0 and so R_h cannot equal both. If it has dimension 2 there is nothing to show. ∎

From now on the t_h are independent variables, F = K(t_h : all h), N = N(t), and **κ = dim N**. This generic dimension is the smallest possible, so by Lemma 2 min c(σ) = κ. **Suppose κ ≥ 3.** We look for a contradiction. "Generic t*" below means a second set of values, independent of the first where we say it differs.

## 5. Structure for κ ≥ 2

*Every hexagon is active.* R_h does not depend on t_h. So by Lemma 1 either R_h meets the generic L_h(t_h) in 0, and all f ∈ N are constant on h, or R_h = P(w_h) for a direction w_h. G permutes the hexagons and acts on N(t) by permuting the t_h, possibly with t → 1/t. This is an automorphism of F, so the alternative is the same for all hexagons. If all f ∈ N were constant on every hexagon they would be constant, as Δ is connected, and κ = 1. So the second alternative holds everywhere: on h, each f ∈ N equals a constant plus β_h(f)·s_{t_h}(w_h), where β_h ≠ 0 is linear on N/constants. Moreover w_h does not depend on t_h.

*Linking.* If β_h and β_k are not proportional, the image of N in V_h ⊕ V_k is 2-dimensional and contains s_{t_h}(w_h) ∈ V_h itself. So R_{hk} ∩ V_h contains s_{t_h}(w_h(t_k)) for all t_h, hence P(w_h(t_k)). This is a maximal isotropic subspace, so it equals R_{hk} ∩ V_h, which does not depend on t_k. Therefore:

> **(4)** if w_h depends on t_k, then β_h and β_k are proportional.

*Symmetry of dependence.* Let f ∈ N(t) and f* ∈ N(t*). Write their components in V_m as s_{t_m}(y_m) and s_{t*_m}(y*_m), with y_m a multiple of w_m. As Λ is isotropic, (2) gives

> **(5)** Σ_m (t_m + t*_m)·[y_m, y*_m] = 0.

Let t and t* differ only in h and k. Then [y_h, y*_h] ≠ 0 if and only if [y_k, y*_k] ≠ 0. As w_h does not depend on t_h, this says: w_h depends on t_k if and only if w_k depends on t_h. (Take f, f* with β ≠ 0 at h and k; if β_h, β_k are not proportional, there is no dependence either way by (4).) Call h, k **linked** in this case, and call the connected components of this relation **blocks**. Blocks are permuted by G, hence have equal size p. Let b = n/p be their number. By (4), all β_h in one block D are proportional. So N/constants maps to a line in V_D, spanned by a vector z_D all of whose components are nonzero.

**Lemma 3.** Up to a scalar, z_D depends only on the t_h with h ∈ D.

*Proof.* The directions w_h, h ∈ D, depend only on t_D by definition. Write y_h = ψ_h·ŵ_h with ŵ_h a function of t_D. Let h, k ∈ D be linked, m ∉ D, and let t* differ from t in h, k, m only. In (5) the term of m vanishes, because w_m depends on none of t_h, t_k, t_m. The terms of h and k are nonzero. So for ρ = ψ_h/ψ_k the product ρ(t)·ρ(t*) depends only on t_D and t*_D. Change t_m and leave t* fixed: ρ(t) does not change. So ρ does not depend on t_m. Since D is connected by links, all ratios inside D are independent of t_m. ∎

Let Z_D ⊂ V_D be the K-span of all values of z_D, that is, of the coefficient vectors of z_D written as a polynomial in t_D.

**Lemma 4.** Z_D is Lagrangian in V_D. So dim Z_D = 2p.

*Proof.* Let R = R_D, with t fixed outside D. Then R ∩ L_D(t_D) = ⟨z_D(t_D)⟩, and R does not depend on t_D, so Z_D ⊂ R (over the larger field). Let g ⊥ Z_D. We show g ∈ R. This gives Z_D^⊥ ⊂ R, so R = R^⊥ ⊂ Z_D ⊂ R.

As g ⊥ z_D(t_D) and ⟨z_D⟩^⊥ = R + L_D(t_D), write g = r + l, with l having components s_{t_h}(u_h). For any t*_D we have z*:= z_D(t*_D) ∈ R, so ⟨r, z*⟩ = 0 and ⟨g, z*⟩ = 0, hence ⟨l, z*⟩ = 0. By (2),

    Σ_{h∈D} (t_h + t*_h)·[u_h, y*_h] = 0.

If t* differs only in h, then y*_h is a multiple of w_h, and we get u_h = c_h·y_h for a scalar c_h. Now let t* differ in two linked positions h, k. Then (t_h + t*_h)c_h[y_h, y*_h] + (t_k + t*_k)c_k[y_k, y*_k] = 0. The same holds with both c's replaced by 1, by (5), and the brackets are nonzero. So c_h = c_k. As D is connected, all c_h are equal, l is a multiple of z_D(t_D) ∈ R, and g ∈ R. ∎

**Lemma 5.** Let M = ⊕_D Z_D, a Lagrangian subspace of V. Then dim M/(M ∩ Λ) = b − κ + 1.

*Proof.* N/constants = Λ ∩ ⊕_D ⟨z_D⟩ is the space of linear relations among the b vectors z̄_D, the images of z_D in V/Λ. So these span a space U of dimension b − (κ − 1). As β_D ≠ 0, some relation involves z̄_D, so z̄_D lies in the span U_D of the other ones, which does not depend on t_D. Hence all coefficient vectors of z_D have their images in U_D ⊂ U. So the image of M in V/Λ is U. ∎

## 6. The contradiction when Δ is simple or p = 1

**Blocks are not single hexagons.** If p = 1, w_h depends on no variable, so w_h is a point of P¹(GF(2)). The assignment h → w_h is canonical, so it is preserved by G. The stabiliser of h contains a rotation of order 3, against (3). So **p ≥ 2**.

**Blocks are independent in Δ.** If a link joins two hexagons of the same block, then all links do, as G is transitive on the ends of links and permutes the blocks. Then there is one block, b = 1, and Lemma 5 gives κ ≤ 2. So from now on each link joins different blocks.

**Cut inequality.** Colour each block red or blue, and let T be the set of red hexagons. Put V_T = ⊕_{h∈T} V_h and M_T = M ∩ V_T, so dim M_T = 2|T|. By Lemma 5,

    2|T| − dim(Λ ∩ V_T) ≤ dim M_T/(M_T ∩ Λ) ≤ b − κ + 1.

Λ ∩ V_T comes from the functions on links that are constant at every blue hexagon and have even sum at every red one. Such a function is given by one value for each blue component (component of Δ restricted to blue) and one for each link inside T. There are |T| conditions. A linear relation among them is a set of red hexagons whose indicator is constant along links inside T, so a union of red components. So, with e(T) the number of links inside T, and subtracting the constants,

    dim(Λ ∩ V_T) ≤ e(T) + #blue components − |T| + #red components − 1.

As 6|T| = 2e(T) + cut, where cut is the number of links between red and blue, 3|T| − e(T) = cut/2. Let e be the number of links with both ends of the same colour, so cut = 3n − e, and let c be the number of one-coloured components. With κ ≥ 3 and b = n/p:

> **(6)** e/2 + c ≥ (3/2 − 1/p)·n + 3 for every colouring of the blocks.

**Now let Δ be simple.** We find a colouring that violates (6). For a hexagon h let d be the number of neighbours of its own colour. Its component has at least d + 1 hexagons, so

    e/2 + c ≤ Σ_h C(d_h),   C(d) = d/4 + 1/(d + 1).

The values C(0), …, C(6) are 1, 3/4, 5/6, 1, 6/5, 17/12, 23/14, a convex sequence. The stabiliser of h is transitive on the six neighbours, so they lie in ν ∈ {1, 2, 3, 6} blocks, 6/ν in each. In particular p ≥ 6/ν. Colour the blocks at random, independently, each colour with probability 1/2. The expected value of C(d_h) is

| ν | expected C | p at least | 3/2 − 1/p at least |
|---|---|---|---|
| 1 | 37/28 = 1.321 | 6 | 4/3 = 1.333 |
| 2 | 65/56 = 1.161 | 3 | 7/6 = 1.167 |
| 3 | 153/140 = 1.093 | 3 (p = 2 below) | 7/6 |
| 6 | 463/448 = 1.033 | 3 (p = 2 below) | 7/6 |

So some colouring violates (6), except possibly for p = 2 and ν ∈ {3, 6}. There (6) reads e/2 + c ≥ n + 3.

*p = 2, ν = 3.* The six neighbours of h are three whole blocks. So two blocks are either completely joined (4 links) or not joined, and the graph Δ₁ of blocks is cubic. Take a 2-colouring of Δ₁ with the largest cut. Each block then has at most one neighbouring block of its own colour. So the one-coloured components are single hexagons (d = 0, cost 1) and complete bipartite graphs K₂,₂ (four hexagons with d = 2, cost 1/2 + 1/4 each). Hence e/2 + c ≤ n.

*p = 2, ν = 6.* The graph Δ₁ of blocks (joined if there is a link between them) is connected and vertex-transitive under G. So it has a matching that misses at most one block. Give matched blocks opposite colours, at random and independently for different pairs. If a neighbour of h lies in the block matched to that of h, it has the other colour. If two neighbours of h lie in matched blocks, exactly one has the colour of h. By convexity of C, replacing two independent neighbours by such a pair does not increase the expected value of C(d_h). So it is at most 463/448 in general, and at most Σ_k (5 choose k)·C(k)/32 = 61/64 if h has a neighbour in the block matched to its own. In each matched pair of blocks at least two of the four hexagons are of the second kind. So the average over the pair is at most (463/448 + 61/64)/2 = 445/448 < 1. An unmatched block adds at most 2·463/448 < 3. So the expected value of e/2 + c is less than n + 3, and some colouring violates (6).

This proves κ ≤ 2 when Δ is simple.

## 7. The doubled case

Now each hexagon h has three neighbours A, B, C, the links at positions 1, 4 going to A, 2, 5 to B and 3, 6 to C. Let Δ₀ be the simple cubic graph of hexagons. G is transitive on its arcs. Thicken Δ₀ to a surface: a disc for each hexagon and a band for each edge, whose two sides are the two links. The matching a = {12, 34, 56} joins A–B, C–A, B–C, using each link once, so it is the boundary of a disc with bands in the cyclic order A, B, C. The matching b = {23, 45, 61} is the same with the reverse order A, C, B and the *same* bands. So c(σ) is the number of boundary curves (faces) of the thickened graph, where bands have given twists, and σ is a free choice of the cyclic order at each vertex. **We show that for any twists some choice gives at most 2 faces.**

*Adding edges.* Adding an edge between two faces merges them. Adding an edge inside one face leaves one face or gives two. We need:

> **(7)** Suppose there is one face, v is a vertex of degree 1, and two edges vu, vw are added (u, w ≠ v). For any positions at u and w there is a position at v such that one face remains.

*Proof.* Add vu. If there are now two faces, both pass v, once each: the two corners at v are on different faces. The face at the corner for vw at w is one of them. Put vw at v into the corner of the other one; the two faces merge. If there is still one face, then the band vu was twisted relative to the face. The face now arrives at v along the old edge twice, once on each side of it, and both times continues along vu. So it passes the two corners at v in opposite directions of rotation around v. For an edge added inside one face, whether the face splits depends on its twist relative to the directions at its two ends. So exactly one of the two corners at v leaves one face. ∎

*Choosing the order.* Δ₀ is simple, connected and edge-transitive, so by Lemma 0 it is cyclically 4-edge-connected, and there is S with one of the three properties in section 2. The final cyclic order at a vertex is fixed only when its third edge is added, so all positions are allowed on the way.

- *S a tree, complement independent.* The tree has one face. Each v outside S has its three neighbours in S. Add one edge (v is then a leaf, one face), then the other two by (7). At the end there is one face.
- *S a tree, complement with one edge vv′.* Add the other outside vertices as before. Attach v and v′ to S by one edge each. Add the other edge from v to S and the edge vv′ by (7). Then add the last edge at v′. At most two faces.
- *S two trees, complement independent.* As Δ₀ is connected, some v outside S has neighbours in both trees. With two edges at v this makes one tree, so one face. Add the other outside vertices as before, and last the third edge at v. At most two faces.

This proves min c(σ) ≤ 2 in the doubled case, and Theorems 1 and 2. ∎

## 8. Computer checks

They check the steps and do not replace a reader.

| check | program | result |
|---|---|---|
| Theorem 2 itself: random Cay(⟨x, c⟩; x, c) with x⁶ = c² = 1 and graphs on cosets of ⟨r⟩ in ⟨x, r, c⟩ with ⟨x, r⟩ dihedral of order 12 and rc = cr; no cycle shorter than 6 | `check_girth6_graphs.py` | 12,361 graphs (repeats possible), up to 2,304 vertices, always at most 2 cycles. 1,442 are Cayley graphs with no parity map, the case left open in [EDGE_TRANSITIVE.md](EDGE_TRANSITIVE.md); 6,282 are of the coset kind |
| Section 5 without any symmetry: min c(σ) = κ, linking is symmetric, dim Z_D = 2\|D\|, z_D depends only on t_D, Lemma 5, and the cut inequality for every colouring of the blocks | `check_girth6_lemmas.py` | about a million random systems of 2 to 6 hexagons; more than 25,000 with κ ≥ 3 and every hexagon active, with blocks of size 1 to 4; no failure |
| Section 7: least number of faces over all cyclic orders | `check_girth6_faces.py` | K₄, all 64 twist patterns: 2. K₃,₃, all 512: 1. Heawood graph, 40 random patterns: 1 |
| The numbers in the table of section 6 | `check_girth6_costs.py` | exact fractions |

The second session wrote its own code, without reading ours: over 200 graphs of girth 6 with up to 1,500 vertices, including the doubled case, and 1.4 million random hexagon systems, 128,000 of them active with κ ≥ 3. No failure.

Our lemma check works over GF(2¹⁶) with random values in place of variables. A few times per run a value is unlucky; the program then draws again, and a real failure would persist.

    python3 check_girth6_graphs.py 1 60     # seed, seconds
    python3 check_girth6_lemmas.py 1 60
    python3 check_girth6_faces.py; python3 check_girth6_costs.py

## 9. What is used, and prior work

**Used without proof:** the classification of Potočnik and Vidali (read through a page-reading tool, including its Theorem 1); Payan and Sakarovitch 1975, as quoted in [Glover and Marušič](https://arxiv.org/pdf/math/0508647), Proposition 3.2 (we did not see the original); a connected vertex-transitive graph has a matching missing at most one vertex (Godsil and Royle, *Algebraic Graph Theory*, section 3.5).

**Known before.** Type (a): Hamilton cycles in torus maps of this kind have been studied for a long time, and these graphs are Cayley graphs of generalised dihedral groups. Type (b): Glover and Marušič proved it for Cayley graphs of (2, s, 3)-groups. The argument in section 2 is theirs; it needs only the triangulation, so it also covers graphs that are not Cayley graphs. Cubic Cayley graphs of girth at most 6: Aboomahigir and Nedela ([2019](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/view/1034)). According to the second session, which read it through a page-reading tool, it lists a² = b⁶ = 1 as undecided, with no path result. Section 7 is close to known results on upper embeddable graphs.

**Not found** in a short search: a proof for type (c), or Theorem 1 as a whole. The structure in section 5 is close to the theory of linear matroid and delta-matroid parity (Lovász; Geelen, Iwata, Murota). An expert may recognise it. Do not call the result new before someone has checked.

## 10. Still open

- A Hamilton *cycle* for all these graphs. For bipartite X of type (c) with an even number of cycles, these choices can never give one.
- Girth 7 and more. With 2k-gons, k ≥ 4, the space V₀ has no splitting like (2), and we have no replacement.
