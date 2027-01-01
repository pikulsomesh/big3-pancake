# Hamilton cycles from a constant number of random generators

**Status.** Found and written by an AI session on 26 December 2026. Both theorems are machine-checked in Lean ([`lean/RandomSL2`](lean/RandomSL2)), with three published theorems as stated assumptions. A second AI session compared those three with the papers and the Lean statements with this text, and found no gap; it did not recompile the Lean files. No independent expert has reviewed this yet. We are not aware of an earlier proof, after a short search only. The full Lovász conjecture remains open.

## 1. Results

Write G = SL(2, p) for a prime p, and let X(x₁, …, x_k) be its Cayley graph with generators x₁^{±1}, …, x_k^{±1}. Its degree is d = 2k when these are distinct.

**Theorem R1 (no short relations).** For every τ > 0 there are d₀ and p₀ such that the following holds for all primes p ≥ p₀ and all d = 2k ≥ d₀ with d⁴⁰⁰ ≤ p^τ. If no nontrivial reduced word of length at most M in x₁, …, x_k equals 1 in SL(2, p), where M ≥ τ·log p / log d, then X(x₁, …, x_k) has a Hamilton cycle.

For τ above about 6 the condition cannot be met, because there would be more words of length M/2 than elements of the group.

**Theorem R2 (random generators).** There is an absolute constant d₀ such that for every η > 0, all large primes p and all k with d₀ ≤ 2k ≤ p^{1/800}, all but a proportion η of the k-tuples in SL(2, p) give a Cayley graph with a Hamilton cycle.

So a constant number of random generators is enough, however large p is. The constant is not explicit.

**What was known.** For every group of order n, C·log n random generators give a Hamiltonian Cayley graph with high probability ([Draganić, Montgomery, Munhá Correia, Pokrovskiy, Sudakov](https://arxiv.org/abs/2402.06603), Theorem 1.8). With deterministic generators, every connected Cayley graph of degree at least [n^{1−c}](https://arxiv.org/abs/2603.08675) has, for large n, a Hamilton cycle, and a bound of about (log n)¹³ is [claimed](https://github.com/ShengtongZhang-alt/lovasz-opus) but not refereed. All of these need a degree that grows with n.

For special generators, bounded degree was already known. [Pak and Radoičić](https://www.math.ucla.edu/~pak/papers/hamcayley9.pdf), Theorem 3, give explicit cubic Hamiltonian expanders on PSL(2, p) for p ≡ 1 (mod 4). [WIDER.md](WIDER.md), Theorem W4, covers almost all third generators c in a cubic family with (ab)³ = 1. R1 and R2 have no such special relation among the generators, but they need a large constant degree and are only for SL(2, p).

**How new it is.** The ingredients are standard: Bourgain and Gamburd's expansion method and the 2024 theorem on Hamilton cycles in expanders. The step we did not find written down is that the Bourgain–Gamburd method gives more than a spectral gap. It makes the ratio λ/d as small as we like once d is a large constant, and that is what the Hamilton cycle theorem needs. An expert may consider this a direct consequence.

## 2. What is assumed

The Lean theorems take these published results as hypotheses, under the names given.

1. `PublishedExpanderHamilton`: there is C such that every d-regular graph on at least 3 vertices, whose eigenvalues other than the trivial one are at most d/C in absolute value, has a Hamilton cycle ([same paper](https://arxiv.org/abs/2402.06603), Theorem 1.5).
2. `PublishedFlattening`: ℓ² flattening in SL(2, p) ([Bourgain and Gamburd 2008](https://annals.math.princeton.edu/wp-content/uploads/annals-v167-n2-p07.pdf), Proposition 2). If a symmetric probability measure ν has ‖ν‖_∞ < p^{−γ}, ‖ν‖₂ > p^{−3/2+γ} and (ν∗ν)(H) < p^{−γ} for all proper subgroups H, then ‖ν∗ν‖₂ < p^{−ε}‖ν‖₂, where ε > 0 depends only on γ and p is large.
3. `PublishedSubgroups`: for p ≥ 5 a proper subgroup of SL(2, p) is metabelian or has at most 120 elements (from Dickson's list).

The first two were read through a page-reading tool, not in the original PDFs. Their statements in `Main.lean` are what a reader should compare with the papers.

Everything else is proved in Lean from mathlib, including the lower bound of Frobenius for the dimension of representations, the count of words in a free group, and the girth of random generators.

## 3. Proof of R1

Let ν_l be the distribution of the random walk after l steps, and l = ⌊L/100⌋ with L = τ·log p / log d.

*Counting words.* In the free group, at most 2^l·d^{(l−|x|)/2} words of length l have product x. This follows by induction on l, because one letter shortens x and the others lengthen it. There are no relations of length up to M, so ν_l(g) ≤ (2/√d)^l for all g. For d ≥ 16 this is at most d^{−l/4} ≤ p^{−τ/800}.

*Subgroups.* Let H be a metabelian proper subgroup, and let u, v be reduced words of length at most l whose values lie in H. Put w = uvu⁻¹v⁻¹. In H, w commutes with u⁻¹wu and v⁻¹wv. These are relations of length at most 20l, so they hold in the free group. If w ≠ 1, then u and v both normalise the cyclic centraliser of w, so they lie in it (free groups are torsion-free with cyclic centralisers), and then they commute, a contradiction. So all such words commute, they lie in one cyclic group, and there are at most 2l + 1 of them. Hence ν_l(H) ≤ (2l + 121)(2/√d)^l. This also covers subgroups with at most 120 elements. Since ν_n(gH)² ≤ ν_{2n}(H), the bound passes to cosets and to all longer walks, with a square root.

*Flattening.* So ν_l, ν_{2l}, ν_{4l}, … satisfy the hypotheses of flattening with γ = min(τ/3200, 1/8), until the norm drops to p^{−3/2+γ}. That takes at most J = ⌈3/(2ε)⌉ doublings. **J depends on τ but not on d.** Let m = 2^j·l be the length reached.

*Eigenvalues.* Let t be an eigenvalue on functions of sum zero. Its eigenspace is a nontrivial representation of SL(2, p), so it has dimension at least (p − 1)/2. Comparing with the Hilbert–Schmidt norm of the m-step walk gives

    (|t|/d)^{2m} ≤ 8p²·‖ν_m‖₂² ≤ 8p^{−1+2γ} ≤ p^{−1/2}.

As m ≤ 2^J·τ·log p/(100·log d), this gives |t| ≤ d^{1−κ} with κ = 25/(2^J·τ) > 0 independent of d and p. So d/|t| ≥ C once d is large, and the theorem on expanders gives the cycle. An eigenvalue −d is excluded in the same way, so the graph is never bipartite. ∎

## 4. Proof of R2

The proportion of k-tuples with a nontrivial relation of length at most M is at most (2k² + M²(2k)^M)/p, for k ≤ p. (Similar results with better constants are known for fixed k: [Gamburd, Hoory, Shahshahani, Shalev, Virág](https://arxiv.org/abs/0707.1833).) The proof avoids algebraic geometry.

Let v_j = (1, j), let ω be the area form on 𝔽_p², and N_j = v_j·ω(v_j, ·), so that N_j² = 0. Replace a uniformly random tuple (y_j) by y_j(1 + tN_j) with t ∈ 𝔽_p. For each t this is again uniform. The value of a reduced word of length n is then a polynomial in t of degree at most n. Its leading coefficient is a product of terms ω(·, ·) between the vectors v_j and z_j = y_j v_j. It is nonzero if no two different ones among these 2k vectors are parallel. That fails for a proportion of at most 2k²/p of the tuples. Otherwise at most n values of t make the word trivial. There are at most (2k)^n words of length n, and summing gives the bound.

With M = ⌈log p/(2·log 2k)⌉ the bound tends to 0 for 2k ≤ p^{1/800}, and R1 with τ = 1/2 applies. ∎

**Remark (not in Lean).** For 2k above C·log p, the published theorem on C·log n random generators applies. So the upper limit on k in R2 should not matter.

## 5. Computed

[`check_random_sl2.cpp`](check_random_sl2.cpp) takes random generators, estimates the second eigenvalue by power iteration, and looks for a Hamilton cycle by rotations. It then checks the cycle edge by edge. For p = 13, 23, 37 and d = 4, 6, 10, 16, 32 (35 graphs, up to 50,616 vertices) it found a cycle every time. The ratio λ/d was 0.85 to 0.95 for d = 4 and 0.34 to 0.38 for d = 32, against the comparison value 2√(d−1)/d of 0.87 and 0.35.

This says nothing about the size of d₀, which the proof leaves very large.

## 6. What does not work, and what is open

- **Small degree.** The method needs λ/d below a small absolute constant, and λ/d is at least about 2/√d. So it says nothing for cubic graphs, the main case in this folder.
- **Every generating set of constant size.** If most generators lie in a proper subgroup, λ/d stays near 1 whatever the degree. Such graphs need an argument that joins cosets. For SL(2, p) the large proper subgroups are metabelian, so the pieces are simpler groups, but joining them with few edges is not solved here.
- **Flattening alone, without the girth condition.** If one only knows that no coset of a proper subgroup contains more than a small proportion of the generators, each doubling gains just a constant factor. That needs about log p doublings, so walks of length a power of p, and gives no useful bound.
- **Other groups.** For groups of Lie type of bounded rank, flattening and expansion for random generators are known. The missing part is the subgroup estimate with constants independent of d. We expect the same result there, but have not proved it. For symmetric groups, even a spectral gap for a constant number of random generators is open, as far as we know.
- **Graphs that do not expand.** For every connected vertex-transitive graph, [a 2026 paper](https://arxiv.org/abs/2610.02053) gives a cycle through a constant proportion of the vertices, and through (1 − d^{−1/100})n of them for large d. Closing the last gap needs spare edges at each vertex, and we found no way to do that at bounded degree.
