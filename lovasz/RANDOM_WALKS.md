# Short relations from random walks

**Status.** A written proof with computer checks, by an AI session. A second AI session re-derived sections 2 to 4, compared the quoted expansion theorem with its published statement, and found no gap. No independent expert has reviewed it yet. It uses Theorem C of [HARD_CASE.md](HARD_CASE.md) and one published expansion theorem. The full Lovász conjecture remains open.

## 1. Result

Take these matrices, read projectively:

    a = [[1/2, 3/4], [1, −1/2]],  b = [[1, 0], [0, −1]],  c = [[5, −12], [2, −5]].

They are involutions with determinant −1, and ab has determinant 1 and trace 1, so (ab)³ = 1. Write χ for the Legendre symbol mod p, and let 𝒫 be the set of primes p with

> p ≡ 3 (mod 4), χ(6) = χ(105) = 1, χ(345) = −1.

The numbers −1, 6, 105, 345 are independent modulo squares, so 𝒫 contains 1/16 of all primes.

**Theorem E.** For every p in 𝒫, except for a set with only O((log x)²) members up to x, the Cayley graph X_p = Cay(PGL(2, p); a, b, c) has a Hamilton cycle. For all large p in 𝒫, X_p lies in the hard case: |ac| and |bc| are odd, X_p is bipartite and |G| is divisible by 4.

These are not the groups with generators of Theorem D: abac does not have order 2 for large p. The constants are not explicit, so the theorem does not tell us whether a particular prime is covered. Section 5 does that for some primes by computer.

**What was known.** Cubic Hamiltonian expanders on PSL(2, p) are not new: Pak and Radoičić ([Theorem 3](https://www.math.ucla.edu/~pak/papers/hamcayley9.pdf)) give them for p ≡ 1 (mod 4), with two commuting involutions. There the Hamilton cycle comes from the commuting pair, not from expansion. See [PRIOR_WORK.md](PRIOR_WORK.md).

**The idea.** Theorem C needs a word a x₁ a x₂⋯a x_r = 1, xᵢ ∈ {b, c}, with r even, r ≤ m/2, and no point visited twice. A random word of length C·log p is almost uniform on the group, so it equals 1 with the expected probability. The work is to show that most such words do not revisit a point.

## 2. The groups mod p (p in 𝒫, p large)

D = ⟨b, c⟩, m = |bc|, l = |ac|, N = [[0, 6], [1, 0]] (its fixed points ±√6 are those of bc), T = the torus fixing ±√6. So D lies in the normaliser N(T).

- *Generation.* The rotations generate PSL(2, p) for large p (section 3), and the determinants are non-squares, so G = PGL(2, p). A generator has non-square determinant, so X_p is bipartite. |G| = p(p² − 1) is divisible by 8.
- *Odd orders.* bc and ac have determinant 1 and discriminants 96 and 105/4, which are squares mod p. So their orders divide (p − 1)/2, which is odd. Hence l and m are odd and v = |G|/2m is even.
- *D ∩ aDa = 1.* An element of the intersection preserves the pairs {±√6} and {a(±√6)}, which are disjoint for large p. An element ≠ 1 has at most two fixed points. So it is N or aNa, or it swaps both pairs. The first two would need tr(N·aNa) = 0, but this is 537/16. The only involution that swaps both pairs is t = Na − aN = [[21/4, −6], [1, −21/4]], of determinant −345/16. This is a square for p in 𝒫. But the elements of D with square determinant are the powers of bc, which lie in T, and t does not. So t ∉ D.
- *m is large.* If |bc| = n, then p divides the nonzero numerator of an entry of the integer matrix (bc)ⁿ, which is at most e^{O(n)}. So at most O(n) primes have |bc| = n, and at most O(y²) have |bc| ≤ y. With y = C·log x, all but O((log x)²) primes up to x have m > C·log p.

By Theorem C it remains to find, for large p in 𝒫, an even r = O(log p) and a word of length r with product 1 and distinct points. Take C ≥ 2r/log p.

## 3. Words that do not close up early

Over the real numbers a, b, c are reflections of the hyperbolic plane, with mirrors ending at (−1/2, 3/2), (0, ∞) and (2, 3). The mirrors of a and b meet at angle π/3 on the side that contains the mirror of c, and the other pairs are disjoint. By Poincaré's theorem Γ = ⟨a, b, c⟩ is discrete with fundamental domain P between the mirrors and only the relations a² = b² = c² = (ab)³ = 1. So Γ = S₃ *_{⟨b⟩} ⟨b, c⟩ with S₃ = ⟨a, b⟩.

Call a word a x₁⋯a x_h **good** if it has no two consecutive b among the xᵢ.

**Lemma 4.** In Γ, a nonempty good word is not in N(T).

*Proof.* (i) It is not in D = ⟨b, c⟩. Between consecutive c's it reads a, or a b a, and it ends in c or in b. So it is a product alternating between c and elements a, aba, ab of S₃ outside ⟨b⟩. This is a reduced form in the amalgam, with at least one syllable from S₃. (ii) Γ ∩ N(T) = D. The axis of bc is the common perpendicular of the mirrors of b and c. Its segment between them lies in P: otherwise the mirror of a would cut off a triangle with angles 2π/3 and π/2. Hence the images of P under D cover the axis. If g ∈ Γ preserves the axis, then gP meets it in an interior point, so gP = dP with d ∈ D, and g = d. ∎

**Lemma 5.** There is c₀ > 0 such that, for large p, no nonempty good word of length ≤ c₀·log p lies in N(T) mod p.

*Proof.* g ∈ N(T) means gN = Ng or gN = −Ng. For a good word of length h the entries have denominator dividing a power of 2 and numerators at most K^h. By Lemma 4 both gN − Ng and gN + Ng are nonzero over the rationals, so they are nonzero mod p if K^h is smaller than a fixed fraction of p. ∎

**The walk.** Take three blocks of length 6, written by their xᵢ:

    U₁ = b c c c c c,  U₂ = b c b c c c,  U₃ = b c c b c c.

Each starts with b and ends with c, so every product of blocks, also read cyclically, is good. As matrices they are in SL(2, ℤ[1/2]). Let S be the set of the six elements Uᵢ⁻¹Uⱼ, i ≠ j. With C = ac and B = abac we have y = U₁⁻¹U₂ = C⁻⁴BC² and U₁⁻¹U₃ = CyC⁻¹. Here y is conjugate to BC⁻² = abca, so to bc, and is hyperbolic. If ⟨y, CyC⁻¹⟩ were elementary, C would preserve the axis of y, so y and C, and then B and C, would lie in an elementary group. But BC⁻¹ = ab and C = ac generate the rotation subgroup of Γ, which is not elementary. So ⟨S⟩ is non-elementary and Zariski dense in SL₂.

> **Theorem (Salehi Golsefidy and Varjú, [Expansion in perfect groups](https://arxiv.org/abs/1108.4900), Theorem 1).** If S is a finite symmetric subset of GL_d(ℤ[1/q₀]) and the connected component of the Zariski closure of ⟨S⟩ is perfect, then the Cayley graphs of ⟨S⟩ mod q are expanders for square-free q prime to q₀.

(For subgroups of SL(2, ℤ) this is due to Bourgain and Gamburd, 2008.) Expander means here that |∂X|/|X| is bounded below for sets X of at most half the vertices. By Cheeger's inequality this keeps the second largest eigenvalue of the average over S away from 1. It says nothing about eigenvalues near −1, and we do not need that, as we now see.

⟨S⟩ maps onto G₀ = PSL(2, p) for large p: this is strong approximation for Zariski dense subgroups of SL₂ (Matthews, Vaserstein and Weisfeiler, 1984). Let M be the average of the three translations by U₁, U₂, U₃ on functions on G₀. Then M*M = ⅓ + ⅔·(average over S) is a positive operator, so only its top eigenvalue on functions of mean 0 matters, and there is δ < 1, independent of p, with ‖M‖ ≤ δ on functions of mean 0. Therefore, for a product w of k independent random blocks:

> **(7)** |P(w = g) − 1/|G₀|| ≤ δᵏ for every g ∈ G₀.
>
> **(8)** P(w ∈ gD′) ≤ |D′ ∩ G₀|/|G₀| + δᵏ for every subgroup D′ of G and every g ∈ G.

For (8), use the walk on the cosets of D′ ∩ G₀ in G₀ instead of on G₀. Functions on the cosets are functions on G₀, so the bound δ still holds, and the starting vector is one coset, of norm 1.

## 4. Proof of Theorem E

Choose K = O(log p) with δᴷ ≤ 1/(2|G₀|), and let w be a product of k = 2K + 2 random blocks, r = 6k. By (7),

    P(w = 1) ≥ 1/(2|G₀|).

Suppose w = 1 and pᵢ = pⱼ with 1 ≤ i < j ≤ r. The letters i+1, …, j form a word in D, and so do the remaining letters read cyclically, as the total product is 1. Both are nonempty good words. Together they contain at least k − 2 = 2K complete blocks, so one of them, the *long* one, contains at least K. Call the other one the *short* one. Let it have h letters.

- If h ≤ c₀·log p, it is not in D, by Lemma 5.
- Otherwise it contains at least h/6 − 2 complete blocks. Fix the letters of the incomplete blocks. The short word is in D when the product of its complete blocks lies in a set gDg′ = gg′·(g′⁻¹Dg′), so by (8) this has probability at most m/|G₀| + δ^{h/6 − 2} ≤ p^{−c₁} for some c₁ > 0, since m/|G₀| = O(p⁻²).

Given all blocks that are not complete blocks of the long word, w = 1 prescribes the product of at least K independent blocks, which by (7) has probability at most 3/(2|G₀|). So each pair i < j contributes at most (3/2)·p^{−c₁}/|G₀|, and all pairs together

    P(w = 1 and some point is repeated) ≤ r²·(3/2)·p^{−c₁}/|G₀| = o(1/|G₀|).

This is less than P(w = 1). So for large p some word w has product 1 and r distinct points, with r = 12K + 12 even and O(log p). By section 2, for p in 𝒫 outside the exceptional set we have m ≥ 2r and m ≥ 18, and D ∩ aDa = 1. Theorem C gives a Hamilton cycle. The finitely many small primes go into the exceptional set. ∎

**Scope.** The same argument works for other rational a, b, c, as long as they generate a non-elementary discrete group of this shape, bc has infinite order, and p is restricted to primes with D ∩ aDa = 1. That last condition is a real restriction: an involution t commuting with a always exists, and it often lies in D.

## 5. Computer checks

- `check_facts.py`: the determinants, discriminants, t and tr(N·aNa) above in exact arithmetic. For all 55 primes of 𝒫 between 11 and 6000 it computes D ∩ aDa = 1 and that l and m are odd.
- `check_short_words.py`: looks for a word that meets every condition of Theorem C, by a random search. It checks the product, all r points and r ≤ m/2 exactly. Tried on 14 primes of 𝒫, found for 12:

| p | m | r | | p | m | r |
|---|---|---|---|---|---|---|
| 263 | 131 | 28 | | 1319 | 659 | 40 |
| 307 | 153 | 26 | | 1367 | 683 | 38 |
| 571 | 285 | 34 | | 1511 | 755 | 40 |
| 1103 | 551 | 36 | | 1559 | 779 | 36 |
| 1151 | 575 | 40 | | 1579 | 263 | 40 |
| 1171 | 585 | 36 | | 2087 | 149 | 40 |

The two failures are p = 311 (m = 31) and p = 743 (m = 53). Both have small m, which is the kind of exception the theorem allows for. For the 12 primes in the table Theorem C gives a Hamilton cycle. For p = 263 (18,191,184 elements) and p = 307 (28,934,136 elements) the second session built the whole cycle and walked it through all of G (`check_walk.cpp`). The other ten were not walked.

    python3 check_facts.py; python3 check_short_words.py 263 307 571
    g++ -O3 -march=native -o check_walk check_walk.cpp && ./check_walk 263 80 1   # p, seconds, seed

## 6. What is still open

[UNIFORM.md](UNIFORM.md) removes the condition D ∩ aDa = 1 and covers small |bc| when |ac| is large. The list below is what was open before it.

The hard case for all other groups: those where D ∩ aDa ≠ 1, where |bc| is small compared with log|G|, or where no uniform expansion is known. The case (ab)ᵏ = 1 with k ≥ 4 is untouched.
