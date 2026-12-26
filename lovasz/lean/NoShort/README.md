# Groups without short extra relations

This folder proves Theorem I of [`../../EVEN.md`](../../EVEN.md) with nothing assumed. The proof is not the one on that page. It uses no hyperbolic geometry and gives an explicit bound.

Δ is the group ⟨a, b, c | a² = b² = c² = (ab)³ = (bc)ᵐ = (ac)ˡ = 1⟩ with m ≥ 21 and l ≥ 4 even. In Lean it is `Tri m l`, a presented group with generators `ta`, `tb`, `tc`.

## Statements

| result | Lean | file |
|---|---|---|
| Theorem I: there is a finite set S of elements ≠ 1 of Δ such that Cay(Δ/N) has a Hamilton cycle for every normal N of finite index that contains no element of S | `theoremI` | `TheoremI.lean` |
| The same for a finite group G: it is enough that every word of length ≤ 2m(8l + 19) that is 1 in G is 1 in Δ | `theoremI_words` | `TheoremI.lean` |

`val a b c L` is the value of the word `L`, a list of letters 0, 1, 2 that stand for a, b, c. The explicit length is new compared with the page and is not optimised.

Not covered: the remarks after Theorem I. That Δ is residually finite, so that infinitely many such N exist, is not proved here. The version with a and b exchanged follows by renaming the generators and is not stated separately.

## Idea of the proof

1. **Heights** (`Rep.lean`, `Tri.lean`). Three explicit reflections of ℝ³ satisfy the relations of Δ. Let ξ be a vector fixed by a and c, and let h(g) be the first coordinate of g⁻¹ξ. Then h(gb) = h(gc) = h(g), and h is constant on ⟨a, c⟩. The main fact (`near`): among the m elements g(bc)ⁱa at most one has height ≤ h(g). So a point gD, D = ⟨b, c⟩, has at most two edges to points that are not higher (`near2`). `exists_geo` collects what is used.
2. **Small sets have large boundary** (`Transfer.lean`). Let G have no short extra relations. A set B of fewer than N points of G, seen from any of its points, lifts to Δ. A highest point of the lift has at most two edges into B. Remove it and repeat: B has at most 4|B| directed inner edges (`edges_le`). So at least |B|(m − 2) triples are cut (`small_cut`; Lean counts each triple six times).
3. **So do large sets.** By the uncrossing lemma `HardCase.Pts.cut_general`, the bound at 2l + 4 points holds for every set with at least 2l + 4 points on both sides (`large_cut`). No estimate of the growth of Δ is needed.
4. **The gadget** (`TheoremI.lean`). Z is the set of the l points (ac)ⁱD. All have height h(1), so by the main fact each point, inside or outside Z, has at most two edges to Z (`edges_poly`, `edges_in_poly`). With steps 2 and 3 this gives the conditions (T), (M) and (K) of the Proposition in section 3 of `EVEN.md` (`HardCase.even_criterion`), and the gadget `HardCase.ShortWalk.hamiltonian` gives the cycle.

## Status

The files were compiled one by one with `lean`; `lake build` was not run. There is no `sorry`, only the axioms `propext`, `Classical.choice` and `Quot.sound` are used, and `leanchecker` accepts the files. No human has reviewed the statements.
