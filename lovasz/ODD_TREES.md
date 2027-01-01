# Odd spanning trees

**Status.** By an AI session on 26 December 2026. The theorem and its use for Cayley graphs (section 4) are fully proved in Lean, with nothing published assumed ([`lean/OddTree`](lean/OddTree), [`lean/Klein/General.lean`](lean/Klein/General.lean)). It was a conjecture in an earlier version of [KLEIN.md](KLEIN.md). A second AI session re-derived the written proof below and section 4, checked the Lean files and found no gap. No independent expert has reviewed it. Short web searches did not find the statement; that is not enough to call it new.

## 1. Statement

For a tree T let A(T) be its adjacency matrix. det(I + A(T)) over GF(2) is the parity of the number of matchings of T, counting the empty one. Call T **odd** if it is 1, that is, if I + A(T) is nonsingular over GF(2).

**Theorem.** Every finite connected graph with minimum degree at least 3 has an odd spanning tree.

The proof gives more: every finite connected graph has an odd subtree T such that no vertex of degree at least 3 outside T is adjacent to T. Minimum degree 2 is not enough: the 5-cycle has no odd spanning tree.

**Related work.** By that session's search, odd trees are studied under other names: "always solvable" in the Lights Out puzzle and "all parity realizable" (Amin and Slater 1996; Amin, Slater and Zhang 2002; [arXiv 2008.08541](https://arxiv.org/abs/2008.08541)). Only the last was read, through a page reader, and it reports nothing on spanning trees. The other two have not been read.

## 2. Proof

One vertex is an odd tree. Let T be an odd subtree of G with the most vertices, and suppose it is not spanning. Let w be a vertex outside T, adjacent to T. We find a larger odd tree. All matrices are over GF(2).

Let h be the number of matchings mod 2. Call a vertex v of T **red** if h(T − v) = 1. Adding a leaf w at v gives h(T + wv) = h(T) + h(T − v), so the new tree is odd exactly when v is not red.

**Step 1.** So every neighbour of w in T is red, or we are done.

**Step 2.** If v is a red neighbour of w and w has a neighbour w′ outside T, then T + vw + ww′ has h = h(T)·2 + h(T − v)·1 = 1, and we are done.

**Step 3, the path lemma.** Now w has three neighbours v₁, v₂, v₃ in T, all red. Take two of them, say v₁ and v₂, and let U = T + wv₁ + wv₂. U has one cycle C. For each edge e of C the graph U − e is a tree on T ∪ {w}, so we are done unless every U − e is even. Assume that.

I + A(U) is nonsingular (solve the equations, using that v₁ and v₂ are red). Let C_x be column x of its inverse. That U − ab is even gives

  1 + C_a(b) = C_a(a) C_b(b) for every edge ab of C.  (1)

Let a, b, c be consecutive on C, and let H be U without the edges ab and bc. The component B of b in H is the *branch* at b and does not contain a or c. As I + A(H) is symmetric, two functions f, g that satisfy the homogeneous equations on B except at b satisfy

  g(b) · (L f)(b) = f(b) · (L g)(b), where L = I + A(H).  (2)

- *C_b(b) = 1.* Otherwise C_b(a) = C_b(c) = 1 by (1). Equation b for the column C_b then gives (L C_b)(b) = 1. By (2) for C_b and C_a, C_a(b) = 0. But C_a(b) = C_b(a) = 1.
- *The branch is trivial.* So all diagonal entries on C are 1, and C_a(b) = 0 for each edge ab of C by (1). Hence (L C_b)(b) = 1, and (2) gives (L f)(b) = f(b) for every f that satisfies the homogeneous equations on B except at b. So on C the equation at b is just f(b) + f(a) + f(c), as if the branch were not there.

Follow the column C_w around C from w. The values are 1, 0, 1, 1, 0, 1, 1, 0, …, and they must end with 0 at the other neighbour of w. So **the distance in T between v₁ and v₂ is divisible by 3.**

**Step 4, three paths.** This holds for all three pairs. The paths in T between v₁, v₂, v₃ meet in one vertex c. Let ℓ₁, ℓ₂, ℓ₃ be the distances to c. All pairwise sums are 0 mod 3, so each ℓᵢ is 0 mod 3, and at most one of them is 0. Say ℓ₁, ℓ₃ ≥ 3.

Let T″ be T + wv₁ + wv₂ + wv₃ without the first edge from v₁ towards c and the second edge from v₃ towards c. It is a tree on T ∪ {w}. We show that it is odd. Let f be in the kernel of I + A(T″). All branches off the three paths are trivial, except perhaps the one at c, so f satisfies the plain path equations.

- On leg 3, the first two equations are f(v₃) + f(w) + f(u) = 0 and f(u) + f(v₃) = 0, so f(w) = 0. Then f(v₁) = f(w) = 0, and the equation at w gives f(v₂) = f(v₃).
- The rest of leg 1 has ℓ₁ − 1 ≡ 2 vertices before c, with values α, α, 0, α, α, 0, …, α, α, so f(c) = 0.
- Leg 2 starts with 0 at w and period 3, so f(v₂) = f(c) = 0, and f = 0 on leg 2. So f(v₃) = 0.
- The rest of leg 3 gives its first value equal to f(c) = 0, so f = 0 on leg 3.
- Now the branch at c, for the cycle through legs 1 and 2, satisfies the homogeneous equations except at c. So the equation at c is f(c) + α + 0 = 0, and α = 0.

So f = 0 on the paths and at w. Then f is in the kernel of I + A(T), so f = 0. T″ is odd and larger than T, a contradiction. ∎

## 3. Checks

- **Lean.** `OddTree.odd_spanning_tree` follows the proof above. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker` passes.
- **As an algorithm.** `python3 check_odd_tree_proof.py` runs the four steps on 4,000 random graphs with 4 to 40 vertices and minimum degree at least 3, and recounts matchings each time. It always reaches an odd spanning tree. All four moves occur, the last one 190 times.
- **Second check.** The other session's own program (not kept here) made 25,499 runs with minimum degree at least 3, including all such graphs with at most 7 vertices, and found an odd spanning tree each time. It also walked 69 Hamilton cycles for section 4, in groups of order up to 5,040.

## 4. What it gives for Cayley graphs

[KLEIN.md](KLEIN.md) turns an odd spanning tree of a small quotient graph into a Hamilton cycle. With the theorem above no assumption on that quotient is left:

**Theorem.** Let a finite group be generated by involutions a, b, c, let |bc| = 2r and aba = (bc)^r. Then its Cayley graph for a, b, c has a Hamilton cycle.

*Proof.* Let D = ⟨b, c⟩, z = (bc)^r = aba, and let Γ be the graph of the lines (left cosets of D), joined by a-edges. If a ∈ D, the bc-cycle is a Hamilton cycle. (This never happens: z is central in D, so b = z would be central in D, then |bc| = 2, z = bc and c = 1.) Let a ∉ D.

*r ≥ 3.* The lines gaD, gρaD and gρ²aD, with ρ = bc, are neighbours of gD. They are distinct: otherwise aρᵏa ∈ D with k = 1 or 2. This element commutes with z, so ρᵏ commutes with aza = b. Then ρ²ᵏ = 1, so r divides k. Hence Γ has minimum degree at least 3. It is connected, has an odd spanning tree, and the claim in section 3 of KLEIN.md applies.

*r = 2.* Let ζ = ac. The lines are the cosets ζⁱD, 0 ≤ i < N, where N is the least positive number with ζᴺ ∈ D, and consecutive ones are joined. Conjugation by ζ permutes z, b, bz in a 3-cycle, while ζᴺ commutes with z. So 3 divides N. A path with N vertices, N not 2 mod 3, is an odd tree.

*r = 1.* Then c = b·aba, so the group is generated by a and b, and the ab-cycle is a Hamilton cycle. ∎

This is one family of groups. It does not settle the Lovász conjecture.
