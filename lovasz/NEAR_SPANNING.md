# Nearly spanning cycles in cubic graphs without short cycles

**Status.** Found and written by an AI session on 26 December 2026. All three theorems are machine-checked in Lean ([`lean/NearSpanning`](lean/NearSpanning)), with two results from one October 2026 preprint as stated assumptions. No human has reviewed this. The step from the preprint to these theorems is short, so its authors may well know it; we did not find it stated, after a short search. The full Lovász conjecture remains open.

## 1. Results

All graphs are finite and simple, and n is the number of vertices.

**Theorem G (girth).** There is an absolute constant C such that every connected cubic vertex-transitive graph of girth g has a cycle of length at least (1 − C·g^{−1/80})·n.

**Theorem O (order).** There is an absolute constant C such that the following holds for every connected Cayley graph, of any degree. If a generator has order m ≥ 3, or two different generators of order 2 have a product of order m, then there is a cycle of length at least (1 − C·m^{−1/80})·n.

So along any sequence of such graphs with g → ∞ or m → ∞, a cycle covers all but a vanishing share of the vertices. Both follow from:

**Theorem N.** There is an absolute constant C such that in every connected vertex-transitive graph, disjoint cycles of length at least ℓ and total length M give a single cycle of length at least M − C·ℓ^{−1/80}·n.

**What was known.** [Linear circumference in vertex-transitive graphs](https://arxiv.org/abs/2610.02053) proves that every connected vertex-transitive graph has a cycle of length at least cn, with an absolute c > 0, and at least (1 − d^{−1/100})n for large degree d. It leaves open whether (1 − o(1))n always holds. Theorems G and O give that for graphs of bounded degree under one extra condition: large girth (cubic case), or a generator or product of large order.

**Limits.** C is not explicit and the exponent 1/80 is tiny, so the theorems say nothing about any particular graph of moderate size. They do not give a Hamilton cycle or path.

## 2. What is assumed

From that preprint, under these names in `Merge.lean`:

1. `PublishedMerging` (Lemma 2.3). Suppose that for every vertex set S the components of X − S, without a largest one, satisfy Σ|component|^{1/8} ≤ K|S|. Then for x ≥ x₀(K), two or more disjoint cycles of length at least x and total length M can be replaced by disjoint cycles of length at least 3x/2 and total length at least (1 − 13x^{−1/80})M.
2. `PublishedDichotomy` (from the proof of Theorem 1.1). A large connected vertex-transitive graph satisfies that condition with an absolute K, or has a cycle missing at most n^{19/20} vertices.

The second is a step inside a proof, not a numbered theorem. We read the preprint through a page-reading tool. **Compare both statements with the paper before relying on this note.** It is a preprint, so it may not be refereed.

## 3. Proof

*Theorem N.* If the second alternative of the dichotomy holds we are done, as n^{19/20} ≤ ℓ^{−1/80}·n. Otherwise merge repeatedly. After i rounds the cycles have length at least (3/2)^i·ℓ, so the shares lost add up to at most 13·ℓ^{−1/80}·Σᵢ(3/2)^{−i/80}, a geometric series. The process ends with one cycle. For small ℓ or n the bound is negative once C is large. ∎

*Theorem G.* By symmetry every cut has at least 3 edges (Mader). So deleting s ≥ 1 vertices leaves at most s components, and as n is even, Tutte's theorem gives a perfect matching. Removing it leaves disjoint cycles through all vertices. Each has length at least g. Apply Theorem N with ℓ = g and M = n. ∎

*Theorem O.* The edges of the one generator s, or of the two generators a and b, form disjoint cycles through all vertices. Each contains a coset of ⟨s⟩ or of ⟨ab⟩, so its length is at least m. Apply Theorem N. ∎

The preprint starts from cycles that cover a small constant share of the graph, or from many edges at each vertex. The point here is that symmetry and the absence of short cycles give a full set of long cycles for free, even with three edges per vertex.

## 4. What is left

- **Nearly spanning cycles in general.** The open case is bounded degree with short cycles, where all generators and all products of two involutive generators have bounded order. One would need another family of long disjoint cycles that covers nearly everything. Packing long paths by the usual random "nibble" fails, because neighbouring vertices lie in too many common paths when the degree is bounded.
- **A full Hamilton cycle.** Merging loses vertices in each round, and at degree 3 there are no spare edges to pick them up again. Known methods for that (absorption, or the expander theorem used in [RANDOM_SL2.md](RANDOM_SL2.md)) need large degree. A lossless merge would have to exchange matching edges along alternating cycles, as in the experiments in [OBSTRUCTIONS.md](OBSTRUCTIONS.md). We have no argument that a good exchange always exists. It would have to use more than cuts, because the Petersen and Coxeter graphs have none.
