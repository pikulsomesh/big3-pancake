# Cubic vertex-transitive graphs of girth 6

**Status.** A written proof with computer checks (section 8), by an AI session on 26 December 2026. A second AI session re-derived it, including the later parts that give Hamilton cycles, and found no gap, taking the cited theorems as given. Section 6 has since been replaced by a shorter argument, found by a third AI session while proving the theorems in Lean ([`lean/Girth6`](lean/Girth6/README.md)). The Lean proof of Theorem 2 assumes no published result. The Lean proof of Theorem 1 assumes only the classification of Potočnik and Vidali, as an explicit hypothesis. Section 7 follows that proof. Theorem 3 is also in Lean, with nothing assumed, stated for graphs in which the three edges at a vertex lie on 1, 1 and 2 hexagons; that these are the truncated triangulations is explained there in words only. Another AI session checked section 7 by hand and with its own code, and found no gap. The Remark on parity in section 1 is in Lean too. No independent expert has reviewed any of it, including the Lean statements. The written proof of Theorem 1 uses one published result, listed in section 9. The full Lovász conjecture remains open. For other girths see [GIRTH_OTHER.md](GIRTH_OTHER.md).

## 1. Result

**Theorem 1.** Every connected cubic vertex-transitive graph of girth 6 has a Hamilton path.

[Potočnik and Vidali](https://arxiv.org/html/2005.01635v4), Theorem 1, list these graphs. X is one of:

| type | description | Hamilton path |
|---|---|---|
| (a) | skeleton of a {6,3} map on the torus | section 2, elementary |
| (b) | truncation of an arc-transitive map of type {3, ℓ}, ℓ ≥ 7 | **Theorem 3**, section 7 |
| (c) | truncation of a 6-regular graph with respect to an arc-transitive dihedral scheme | **Theorem 2**, sections 3 to 6 |
| (d) | the Desargues graph | known Hamilton cycle |

In type (c) every vertex lies on exactly one 6-cycle. So the 6-cycles form a 2-factor that every automorphism preserves, and it is enough to prove:

**Theorem 2.** Let X be a finite connected cubic graph of girth 6 in which every vertex lies on exactly one 6-cycle, and let a group G of automorphisms be transitive on the vertices.

1. If X is not bipartite, X has a Hamilton cycle.
2. If X is bipartite, X has a Hamilton cycle, or two disjoint cycles that together cover all vertices. In both cases X has a Hamilton path.

The assumption that X has girth 6 is not used in the proof. Theorem 2 does not need a symmetric a/b colouring of the hexagons and does not need X to be a Cayley graph. For type (c) it also gives the Hamilton paths of [PROOF.md](PROOF.md) and the Hamilton cycles of [NONBIPARTITE.md](NONBIPARTITE.md) by a different argument, without the matroid parity formula.

**Remark (parity).** If X is bipartite, the number of cycles in section 3 has the same parity for all choices: follow each cycle two edges at a time, as a permutation of one colour class; changing one hexagon multiplies it by a 3-cycle, which is even. So the outcome in part 2 can be read off from any single choice: an odd number of cycles means that some choice gives a Hamilton cycle, and an even number means that no choice does.

**Theorem 3.** Let X be the truncation of an arc-transitive triangulation of a closed surface with n triangles, of type (b). Then X has a Hamilton path. If the surface is not orientable, or n ≡ 2 (mod 4), X has a Hamilton cycle.

## 2. Types (a) and (d)

**(a)** X is the hexagonal tiling of the plane divided by a lattice of translations. Take one of its three zigzag directions. The zigzag lines become disjoint cycles C₀, …, C_{r−1} that cover all vertices. Along each cycle the vertices alternate between *left* ones, whose third edge goes to the previous cycle, and *right* ones, whose third edge goes to the next cycle (indices mod r). Start at a left vertex of C₀, go once around and stop at a right neighbour of the start. Its third edge leads to a left vertex of C₁. Repeat up to C_{r−1}. This is a Hamilton path.

**(d)** The Desargues graph is the generalised Petersen graph G(10, 3), whose Hamilton cycle is well known.

## 3. Type (c): set-up

Let X, G be as in Theorem 2, with n hexagons. The edges not on hexagons form a perfect matching; call them **links**, 3n in all. Contracting each hexagon gives a connected 6-regular graph Δ on the hexagons, whose edges are the links. Number the vertices of a hexagon 1, …, 6 in cyclic order.

**The two choices.** A hexagon has two perfect matchings, a = {12, 34, 56} and b = {23, 45, 61}. Choose one in each hexagon, σ ∈ {a, b}ⁿ. The links together with the chosen edges form a 2-factor of X with, say, c(σ) cycles. **We show min c(σ) ≤ 2, and min c(σ) = 1 if X is not bipartite.** This proves Theorem 2: two cycles covering a connected graph are joined by an edge, which gives a Hamilton path.

**Symmetry.** G permutes the hexagons and the links. It is transitive on the vertices of X, that is, on the ends of links.

> **(1)** For each hexagon h, some element of G fixes h and rotates it by a third of a turn.

Indeed the stabiliser of h is transitive on its six vertices. So it acts on h as a group of order divisible by 6 inside the dihedral group of order 12, and such a group contains the rotations of order 3.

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

From now on the t_h are independent variables, F = K(t_h : all h), N = N(t), and **κ = dim N**. This generic dimension is the smallest possible, so by Lemma 2 min c(σ) = κ. **From here to the end of section 6 suppose κ ≥ 2.** "Generic t*" below means a second set of values, independent of the first where we say it differs.

## 5. Structure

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

**Lemma 6.** If there is only one block, then κ = 2 and X is bipartite.

*Proof.* With b = 1, Lemma 5 gives 2 − κ ≥ 0, so κ = 2 and M ∩ Λ = M. Both are Lagrangian, so Λ = M = Z_D, where D is the set of all hexagons. So Λ is spanned by the values of z_D.

For one hexagon let Q be the quadratic form on V₀ given on 0/1-vectors f of even size by

    Q(f) = (number of odd positions in f − number of even positions in f)/2 mod 2.

Since (−1)^i(fᵢ + gᵢ − 2fᵢgᵢ) sums to the value for f + g, we have Q(f + g) = Q(f) + Q(g) + ⟨f, g⟩, and Q(**1**) = 0, so Q is well defined on V₀. It extends to every field F ⊇ K. It vanishes on {1,2}, {3,4}, {5,6} and on {2,3}, {4,5}, {6,1}, hence on L(∞) and L(0), which are isotropic. So Q(s_t(w)) = t²Q(a(w)) + Q(b(w)) + t⟨a(w), b(w)⟩ = t[w, w] = 0. Let Q also denote the sum of these forms over all hexagons. It vanishes on every value of z_D, whose components are of the form s_t(w). On the isotropic space Λ it is additive, with Q(cv) = c²Q(v). So **Q = 0 on Λ**.

Let C be a cycle of X, f ∈ Λ the set of its links, and O and E the numbers of link ends of f at odd and at even positions. So O + E = 2|f|. Inside hexagons C consists of paths joining a position i to a position j, of length ≡ i + j (mod 2), so all of them together have length ≡ O. The length of C is ≡ |f| + O ≡ O − |f| = (O − E)/2 ≡ Q(f) = 0 (mod 2). (If C is a hexagon, its length is 6.) So X is bipartite. ∎

**It remains to show that there is only one block.** Then κ ≥ 2 forces κ = 2 and X bipartite, and Lemma 2 gives Theorem 2.

## 6. There is only one block

**Step 1: p ≥ 4.** Suppose the block D of h has at most three hexagons. Let g be as in (1). It maps D to itself and permutes the other hexagons of D, at most two. So g² fixes each of them, and g⁴ also preserves the two matchings a, b on each. So g⁴ fixes all the variables t_k, k ∈ D, k ≠ h, on which w_h depends. The assignment h → w_h is canonical, so g⁴ maps w_h to itself. But g⁴ rotates h by a third of a turn (g³ is trivial on h), so it permutes p, q, r cyclically. A fixed point of this in P(S) over a field F′ ⊇ GF(2) means a root of x² + x + 1 in F′. Here F′ = GF(2)(t₁, t₂, …), which contains no such root, as GF(2) is algebraically closed in it. This is a contradiction. So

> b = n/p ≤ n/4.

**Step 2: at least 6 links leave every proper nonempty set of hexagons.** Let k be the smallest number of links leaving such a set, and A a smallest set with k links leaving. As the complement has the same number, 2|A| ≤ n. Write δ for the number of links leaving a set. Suppose an image B ≠ A of A under G meets A. Then δ(A∩B) + δ(A∪B) ≤ 2k. Both sets are nonempty and proper, as |(A∪B)ᶜ| ≥ |A∩B|, so both terms are k, and A ∩ B is a smaller such set, a contradiction. So the images of A are equal or disjoint, and a link leaving A lies inside no image of A. By transitivity on links, no link lies inside A. So k = 6|A| ≥ 6.

**Step 3: a cut inequality.** Suppose b ≥ 2. If some link joined two hexagons of the same block, all links would, by transitivity, and there would be one block, as Δ is connected. So every link joins different blocks. Colour each block red or blue, and let T be the set of red hexagons. Put V_T = ⊕_{h∈T} V_h and M_T = M ∩ V_T, so dim M_T = 2|T|. By Lemma 5,

    2|T| − dim(Λ ∩ V_T) ≤ dim M_T/(M_T ∩ Λ) ≤ b − κ + 1.

Λ ∩ V_T comes from the functions on links that are constant at every blue hexagon and have even sum at every red one. Such a function is given by one value for each blue component (component of Δ restricted to blue) and one for each link inside T. There are |T| conditions. A linear relation among them is a set of red hexagons whose indicator is constant along links inside T, so a union of red components. So, with e(T) the number of links inside T, and subtracting the constants,

    dim(Λ ∩ V_T) ≤ e(T) + #blue components − |T| + #red components − 1.

Let c be the number of links between red and blue, and m the number of one-coloured components. As 6|T| = 2e(T) + c, we get 3|T| − e(T) = c/2, and with κ ≥ 2

> **(6)** c/2 − m ≤ b − κ ≤ b − 2.

**Step 4: count.** If the blocks are coloured at random, each link is cut with probability 1/2, because its ends lie in different blocks. So some colouring has c ≥ 3n/2. Then both colours occur, and by step 2 at least 6 links leave each one-coloured component. All of them are cut, and each cut link leaves two components. So 6m ≤ 2c, that is m ≤ c/3. Now (6) gives

    b − 2 ≥ c/2 − c/3 = c/6 ≥ n/4 ≥ b,

a contradiction. So there is only one block, and Theorem 2 is proved. ∎

## 7. Type (b): two hexagons at each vertex

Let X be as in Theorem 3. A vertex u of X is an arc of the triangulation. It lies on two hexagons, the triangles on both sides of its edge, and on one *vertex cycle* of length ℓ ≥ 7. One edge at u, to the reverse arc u′, lies on both hexagons; call it a **double edge**. Each of the other two edges at u lies on the vertex cycle and on one hexagon. Around a hexagon, double edges and vertex-cycle edges alternate. Let G be a group of automorphisms of the triangulation that is transitive on arcs.

**Splitting.** Replace each vertex u by two copies (u, h), (u, h̄), one for each hexagon at u, and join them by a link. Give each hexagon h its own six edges, between the copies (·, h). This is a connected cubic graph X̂ with n disjoint hexagons, whose other edges are the links, as in section 3. No link joins two vertices of the same hexagon: otherwise a triangle lies on both sides of one edge, so by transitivity every edge has the same triangle on both sides, and as the surface is connected there is only one triangle; but the number of edges, 3n/2, is not whole for n = 1. In each hexagon let a consist of the double edges and b of the vertex-cycle edges.

G acts on X̂. It is transitive on links, but it may have two orbits on the ends of links; each orbit then contains one end of every link, because an element exchanging the two ends of one link would merge the orbits. We check what sections 3 to 6 need.

- *Property (1).* If G is transitive on the ends of links, (1) holds as before. Otherwise either G is transitive on hexagons, each hexagon has three ends in each orbit, and its stabiliser is transitive on these three; or there are two orbits of hexagons, and the stabiliser of a hexagon is transitive on its six ends. In all cases the stabiliser acts on h as a group of order divisible by 3 in the dihedral group of order 12, so it contains the rotations of order 3.
- *Every hexagon is active* (section 5). This is clear if G is transitive on hexagons. If there are two orbits, every link joins one to the other. Suppose all f ∈ N are constant on the hexagons of one orbit. Let k be in the other one. The links at the two ends of a double edge of k go to the same hexagon, so f takes the same value on both. So f restricted to k lies in L(∞) as well as in L(t_k), and L(∞) ∩ L(t_k) = 0. So f is constant on k too, hence constant, and κ = 1.
- *Blocks* may have different sizes, but step 1 of section 6 holds for each of them, so b ≤ n/4. Steps 2 to 4 use only that G is transitive on links. Lemmas 1 to 6 do not use G, except for the equal size of blocks, where Lemma 4 becomes dim Z_D = 2|D|.

So some choice σ in X̂ has c(σ) ≤ 2, and c(σ) = 1 if X̂ is not bipartite.

**Back to X.** Contract the links. Consider a double edge uu′ with hexagons h, h̄. If exactly one of them has the choice a, or if both have b, then each of u and u′ has two different chosen edges at it. If both have a, the copies of u and u′ form a 4-cycle of the 2-factor, which contracts to the single edge uu′. So the cycles of σ become disjoint cycles of X and single edges, which together cover X.

- One cycle: this is a Hamilton cycle, as X is not a single edge.
- Two cycles, neither a single edge: an edge joins them, which gives a Hamilton path.
- One cycle and one edge uu′: the other neighbours of u are on the cycle. Start at u′, go to u, then to the cycle and around it. Again a Hamilton path. (Two single edges would give only 4 vertices.)

**When X̂ is bipartite.** A proper 2-colouring of X̂ alternates around each hexagon and changes along links. Orient each hexagon so that its double edges go from colour 1 to colour 2. The two hexagons at a double edge uu′ then use it in opposite directions, because u has different colours in them. So the triangles are coherently oriented. Conversely a coherent orientation gives a 2-colouring. So **X̂ is bipartite if and only if the surface is orientable**. On a surface that is not orientable we get c(σ) = 1, a Hamilton cycle.

If the surface is orientable, the parity of c(σ) does not depend on σ: the Remark in section 1 is stated for X, but its argument applies word for word to the bipartite graph X̂ and its hexagons. The choice b everywhere gives the vertex cycles, so c(σ) ≡ v, the number of vertices of the triangulation. As v − 3n/2 + n = 2 − 2g, we have v ≡ n/2 (mod 2). So for n ≡ 2 (mod 4) the number of cycles is odd, and the least one is 1. This proves Theorem 3, and with it Theorem 1. ∎

## 8. Computer checks

They check the steps and do not replace a reader.

| check | program | result |
|---|---|---|
| Theorem 2 itself: random Cay(⟨x, c⟩; x, c) with x⁶ = c² = 1 and graphs on cosets of ⟨r⟩ in ⟨x, r, c⟩ with ⟨x, r⟩ dihedral of order 12 and rc = cr; no cycle shorter than 6 | `check_girth6_graphs.py` | 14,721 graphs up to 864 vertices (repeats possible). All 4,304 that are not bipartite: one cycle reached. All 10,417 bipartite ones: one or two. An earlier run of 12,361 graphs up to 2,304 vertices: at most two |
| Sections 4 and 5 without any symmetry: min c(σ) = κ, linking is symmetric, dim Z_D = 2\|D\|, z_D depends only on t_D, Lemma 5, Lemma 6, and the cut inequality for every colouring of the blocks | `check_girth6_lemmas.py` | more than a million random systems of 2 to 6 hexagons; tens of thousands with every hexagon active. Lemma 6: 798 systems with one block, all bipartite. With several blocks, systems that are not bipartite do occur, so symmetry is needed |
| Theorem 3: truncations of random regular triangulations of type {3, ℓ}, ℓ ≥ 7, from permutation groups; search in X̂ | `check_girth6_triangulations.py` | 13,040 graphs up to 1,440 vertices (repeats possible). All 6,998 on surfaces that are not orientable: one cycle. All 6,042 on orientable surfaces: two cycles. All had n ≡ 0 (mod 4) |

For the first version (paths), the second session wrote its own code, without reading ours: over 200 graphs of girth 6 with up to 1,500 vertices, including graphs where two links join the same pair of hexagons, and 1.4 million random hexagon systems, 128,000 of them active with κ ≥ 3. No failure. For the present version it tested 172 different graphs of type (c) up to 720 vertices, 23 of them of that kind: all 72 that are not bipartite reached one cycle, and in the 100 bipartite ones the parity never varied and decided the outcome.

Our lemma check works over GF(2¹⁶) with random values in place of variables. A few times per run a value is unlucky; the program then draws again, and a real failure would persist.

    python3 check_girth6_graphs.py 1 60     # seed, seconds
    python3 check_girth6_lemmas.py 1 60
    python3 check_girth6_triangulations.py 1 60

## 9. What is used, and prior work

**Used without proof:** the classification of Potočnik and Vidali (read through a page-reading tool, including its Theorem 1). Nothing else is needed, and Theorems 2 and 3 need no published result.

**Known before.** Type (a): Hamilton cycles in torus maps of this kind have been studied for a long time, and these graphs are Cayley graphs of generalised dihedral groups. Type (b): Glover and Marušič proved it for Cayley graphs of (2, s, 3)-groups. Their method, with a theorem of Payan and Sakarovitch on forests in cubic graphs, also gives the Hamilton paths of Theorem 3 and the cycles for n ≡ 2 (mod 4); an earlier version of this page did it that way. For the Cayley graphs with n ≡ 0 (mod 4), [ZIGZAG.md](ZIGZAG.md) goes further. Cubic Cayley graphs of girth at most 6: Aboomahigir and Nedela ([2019](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/view/1034)). According to the second session, which read it through a page-reading tool, it lists a² = b⁶ = 1 as undecided, with no path result.

**Not found** in a short search: a proof for type (c), or Theorem 1 as a whole. The structure in section 5 is close to the theory of linear matroid and delta-matroid parity (Lovász; Geelen, Iwata, Murota). An expert may recognise it. Do not call the result new before someone has checked.

## 10. Still open

- A Hamilton cycle for bipartite X of type (c) when the number of cycles is even. No choice of the kind used here can give one. [STRAIGHT.md](STRAIGHT.md), Theorem 9, finds one for many of these graphs by a change along one closed walk. In type (b), a Hamilton cycle when the surface is orientable and n ≡ 0 (mod 4); part of this is known, see section 9.
- Other girths, and longer even cycles in place of hexagons: see [GIRTH_OTHER.md](GIRTH_OTHER.md).
