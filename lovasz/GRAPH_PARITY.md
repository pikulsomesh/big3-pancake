# Lovász's parity formula for graphs, from the version for vectors

**Status.** Fully checked in Lean, with nothing published assumed: `Graphic.graphic_parity` in [`lean/Graphic`](lean/Graphic). The theorem is Lovász's (1980). This page only describes a proof of it. We have not checked whether this derivation is in the literature. No independent expert has reviewed it yet.

## 1. Statement

V is a finite set of points, with finitely many triples of points. A set S of triples is a *forest* if adding its triples one at a time always joins three different components, that is, if it leaves |V| − 2|S| components.

**Theorem.** The largest forest has size

    min  |V| − |P| + Σᵢ ⌊rᵢ / 2⌋

over partitions P of V and colourings of the triples, where |P| is the number of parts and rᵢ is the drop in the number of parts when the triples of colour i are added to P.

Work in ℚ^V with unit vectors e_x. A triple xyz becomes the pair e_x − e_y, e_x − e_z, and forests become linearly independent sets of pairs. The version for vectors, proved in [`lean/Parity`](lean/Parity), gives

    ν = min  dim K + Σ_c ⌊ρ_c / 2⌋

over all subspaces K, where ρ_c is the rank of colour c modulo K. We must show that some optimal K is spanned by vectors e_x − e_y. Such a K is the same thing as a partition.

**Notation.** U_c is the space of vectors whose sum is zero on every component of colour c. For a set S of colours, U_S is the sum of the U_c, c ∈ S. Write u for the dimension of U, K_c = K ∩ U_c and k_c = dim K_c, so ρ_c = u_c − k_c.

## 2. An optimal K that contains no e_x − e_y

If K contains some e_x − e_y with x ≠ y, contract all such pairs. The value drops by the rank of the contraction for every subspace that contains it, and a partition of the smaller point set lifts back. So use induction on |V|, and assume that **K contains no e_x − e_y**. Among the optimal pairs (K, colouring), choose dim K largest, and then the number of colours largest.

**(a) If ρ_c > 0, it is odd.** If it is even, add to K some vector of U_c outside K. The value does not grow, and K gets larger.

**(b) If colour c splits into two parts A, B on disjoint sets of points, then k_c ≥ k_A + k_B + 2.** Here ρ_A + ρ_B − ρ_c = k_c − k_A − k_B.
- If the difference is 0, giving B a new colour keeps the value.
- If it is 1 and ρ_A, ρ_B are odd, the same holds.
- If it is 1 and both are even, take m = m_A + m_B in K_c but not in K_A + K_B. Then m_A is not in K. Add it to K and give B a new colour: the value is the same and K is larger.

**(c)** So if c has more than one component and k_c > 0, then k_c ≥ 2, and every component that carries a vector of K_c carries at least three points of such vectors.

## 3. The counting bound

Let S₀ be the set of colours with k_c > 0. For S ⊆ S₀ let ℓ_S be the dimension of the sum of the K_c, c ∈ S.

**Claim.** |S| + u_S + Σ k_c ≤ 2ℓ_S + Σ u_c, with sums over c ∈ S.

*The claim proves the theorem.* Every ρ_c with c ∈ S₀ is odd, because K contains no whole U_c. So the claim for S₀ gives u_{S₀} ≤ 2 dim K + 2 Σ ⌊ρ_c / 2⌋. Replace K by 0 and give all colours of S₀ one common colour. The value does not grow, and K = 0 is the partition into single points.

*Proof of the claim.* Let S be a smallest counterexample. Compare S with S minus one colour c. This gives

- K_c = U_c ∩ U_{S∖c} for every c ∈ S, and
- ℓ_S = |S| − 1.

It remains to show that the space of internal relations is larger than that. For a set T of colours let

    K(T) = sum over c ∈ T of U_c ∩ U_{T∖c}.

So K(S) is the sum of the K_c, and K(T) ⊆ K for T ⊆ S.

**Cycle lemma.** Take two partitions of V and a nonempty set X that meets each part of each of them in no point or in at least two. Then some nonzero m supported on X has sum zero on all parts of both partitions, and its restriction to some part of the second one is a single e_x − e_y. (Walk along X, alternating between the two partitions, and stop at the first repetition.)

K(T) is closed under restriction to the components of T, and it contains no e_x − e_y. So **if U_T ∩ U_R ≠ 0, it is not contained in K(T)**. It also follows that every c ∈ S has more than one component, because otherwise K_c would contain some e_x − e_y. By (c), k_c ≥ 2.

Call T *connected* if U_P ∩ U_{T∖P} ≠ 0 for every nonempty proper subset P. By additivity, a smallest counterexample S is connected.

**Taking off a part.** Let T be connected with |T| ≥ 2, let T₁ be a largest connected proper subset, and R = T ∖ T₁. Then U_{T₁} ∩ U_{R'} = 0 for every proper subset R' of R, since otherwise a larger proper subset would be connected. Let ν₀ = dim U_{T₁} ∩ U_R ≥ 1, and let N be the sum over a ∈ T₁ of U_a ∩ U_{T∖a}. A dimension count gives

    dim K(T) = dim N + dim K(R) + (|R| − 1) ν₀.          (∗)

N contains K(T₁) and U_{T₁} ∩ U_R, so dim N ≥ dim K(T₁) + 1. By induction **dim K(T) ≥ |T| − 1** for every connected T ⊆ S.

**One more dimension for S.** Apply (∗) to T = S. We need one more than |S| − 1.

- |R| ≥ 2 and K(R) ≠ 0: the term dim K(R) gives it.
- |R| ≥ 2 and K(R) = 0: then k_d = ν₀ for d ∈ R, so ν₀ ≥ 2, which gives it.
- R = {c}: we show dim N ≥ dim K(T₁) + 2. Suppose not. The cycle lemma gives m ∈ K_c whose restriction to some component Y of T₁ is e_x − e_y. Then N is spanned by K(T₁) and m, so every vector of K_c that vanishes on Y lies in K(T₁). A component of c and a component of T₁ share at most one point, because two common points x, y would put e_x − e_y in K_c. By (c), each component of c that carries a vector of K_c therefore has two such points outside Y. The cycle lemma, applied to the points outside Y that carry vectors of K_c, gives a vector of K_c that vanishes on Y and restricts to some e_x − e_y on a component of T₁. It lies in K(T₁), so e_x − e_y does too, a contradiction.

So ℓ_S = dim K(S) ≥ |S|, which contradicts ℓ_S = |S| − 1. ∎
