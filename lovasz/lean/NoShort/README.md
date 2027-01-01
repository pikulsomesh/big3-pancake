# Groups without short extra relations

This folder proves Theorem I of [`../../EVEN.md`](../../EVEN.md) and Theorem R of [`../../NO_SHORT_RELATIONS.md`](../../NO_SHORT_RELATIONS.md) with nothing assumed. The proofs are not the ones on those pages. They use no hyperbolic geometry and no estimate for the growth of the group, and they give explicit bounds.

Δ is the group ⟨a, b, c | a² = b² = c² = (ab)³ = (bc)ᵐ = (ac)ˡ = 1⟩ with m ≥ 21 and l ≥ 4 even in Theorem I, and l, m ≥ 4, not both even, in Theorem R. In Lean it is `Tri m l`, a presented group with generators `ta`, `tb`, `tc`.

## Statements

| result | Lean | file |
|---|---|---|
| Theorem I: there is a finite set S of elements ≠ 1 of Δ such that Cay(Δ/N) has a Hamilton cycle for every normal N of finite index that contains no element of S | `theoremI` | `TheoremI.lean` |
| The same for a finite group G: it is enough that every word of length ≤ 2m(8l + 19) that is 1 in G is 1 in Δ | `theoremI_words` | `TheoremI.lean` |
| Theorem R: the same as Theorem I for l, m ≥ 4, at least one of them odd | `theoremR` | `TheoremR.lean` |
| The same for a finite group G, with words of length ≤ 2(m + l)(256(m + l) + 17) | `theoremR_words` | `TheoremR.lean` |
| Corollary: if each element ≠ 1 of Δ becomes trivial in only finitely many of the quotients, all but finitely many have a Hamilton cycle | `corollaryR` | `TheoremR.lean` |
| Lemma 14: triples and faces that meet the loop (abac)ⁿ in Δ | `ring_tri`, `face_pair`, `face_zero`, `face_one`, `loop_inj` | `LoopTri.lean`, `LoopQuot.lean` |
| Lemma 16: an element of even length that commutes with abac is a power of abac | `central` | `Central.lean` |

`val a b c L` is the value of the word `L`, a list of letters 0, 1, 2 that stand for a, b, c. The explicit lengths are not optimised. For Theorem R, [`../../EXPLICIT_LENGTH.md`](../../EXPLICIT_LENGTH.md) has a much smaller bound (l + 8 letters a), which is not proved here.

Not covered here: the last sentence of the Corollary of Theorem R, on reductions of a subgroup of PGL(2, K) modulo primes, and the remarks after Theorem I. For primes of degree one and real K, that sentence is proved in [`SmallOrders`](../SmallOrders/README.md). That Δ is residually finite, so that infinitely many such N exist, is not proved here. The version with a and b exchanged follows by renaming the generators and is not stated separately.

## Idea of the proof of Theorem I

1. **Heights** (`Rep.lean`, `Tri.lean`). Three explicit reflections of ℝ³ satisfy the relations of Δ. Let ξ be a vector fixed by a and c, and let h(g) be the first coordinate of g⁻¹ξ. Then h(gb) = h(gc) = h(g), and h is constant on ⟨a, c⟩. The main fact (`near`): among the m elements g(bc)ⁱa at most one has height ≤ h(g). So a point gD, D = ⟨b, c⟩, has at most two edges to points that are not higher (`near2`). `exists_geo` collects what is used.
2. **Small sets have large boundary** (`Transfer.lean`). Let G have no short extra relations. A set B of fewer than N points of G, seen from any of its points, lifts to Δ. A highest point of the lift has at most two edges into B. Remove it and repeat: B has at most 4|B| directed inner edges (`edges_le`). So at least |B|(m − 2) triples are cut (`small_cut`; Lean counts each triple six times).
3. **So do large sets.** By the uncrossing lemma `HardCase.Pts.cut_general`, the bound at 2l + 4 points holds for every set with at least 2l + 4 points on both sides (`large_cut`). No estimate of the growth of Δ is needed.
4. **The gadget** (`TheoremI.lean`). Z is the set of the l points (ac)ⁱD. All have height h(1), so by the main fact each point, inside or outside Z, has at most two edges to Z (`edges_poly`, `edges_in_poly`). With steps 2 and 3 this gives the conditions (T), (M) and (K) of the Proposition in section 3 of `EVEN.md` (`HardCase.even_criterion`), and the gadget `HardCase.ShortWalk.hamiltonian` gives the cycle.

## Idea of the proof of Theorem R

The loop is (abac)ᵏ, which can be long, so it does not lift to Δ as a whole. Write τ = abac. Let m be odd.

1. **Signs of roots** (`Tits.lean`). In the 3-dimensional representation each image of a simple root has all coefficients ≥ 0 or all ≤ 0. This is Tits' theorem for Coxeter groups, proved here by induction on the length.
2. **Lemma 16** (`Central.lean`). An element that commutes with τ preserves the plane spanned by the roots of c and aba. A descent in this plane, with the signs of step 1, shows that it comes from the group ⟨aba, c⟩. If it has even length, it is a power of τ.
3. **The loop in Δ** (`LoopTri.lean`). Take the height of step 1 above, seen from any vector of the cone. Along the points τⁿD it increases strictly once it has started to increase (`up`). Seen from a point of the loop, this shows which points of the loop are neighbours. Seen from the centre of a face, it shows which points of the loop lie on that face.
4. **The loop in G** (`LoopQuot.lean`). If a short word p is a power of abac in G, it commutes with abac in G, hence with τ in Δ, so it is a power of τ (`lift`). So near the loop G looks like Δ. This gives the assumptions of the Proposition in section 4 of `LOOP.md`.
5. **Sets with few crossing triples** (`TheoremR.lean`). Suppose fewer than m triples meet both B and the other points outside the loop, but at least one does. Take the smallest such B with the fewest triples. Its translates under ⟨abac⟩ are equal or disjoint, so only a bounded number of triples meet B and the loop (`few_crossing`). So the whole cut of B is bounded, and by step 3 of Theorem I the set B is small. For small sets the count of inner edges gives at least m triples (`fl_edges`), a contradiction.
6. Theorem L⁺ (`HardCase.loop_sides_hamiltonian`) gives the Hamilton cycle. Groups that are not bipartite, or have an odd number of points, are covered by earlier theorems.

## Status

The files were compiled one by one with `lean`; `lake build` was not run. There is no `sorry`, only the axioms `propext`, `Classical.choice` and `Quot.sound` are used, and `leanchecker` accepts the files. No independent expert has reviewed the statements.
