# Review of ORDER77.md (second Claude session, 27 December 2026)

Result: no gap found in the proof. I could not confirm one finite enumeration and one path; both are needed (points 2 and 3). The list of exceptions can be shortened, and several exceptions really occur, in infinitely many groups (points 6 to 10).

## Checked
1. **Lists.** T2, T3, T4, the 349 orbits on P, all pairs (WW, cross, overlap, TT): same as mine (own code, `l77.py`, `gen77.py`).
2. **Verdicts.** 6,682 lines "excluded" or "finite", in GAP and with an own coset program: no disagreement. Two lines are not confirmed: WW `bcbcbacacabcbcbc & abcbcbacacacabcbca` (excluded), and cross `bcbcbacacabcbcbc & 2:bcbcbacacacabcbcbc` (finite, 2184 points). The first is not needed: treated as open, the 14 pairs do not change. **The second is needed**: it is in closers.txt, and if it is treated as open it becomes a 15th pair. Your check2.cpp does not confirm it either. So it rests on relations.cpp and check_groups.cpp only.
3. **E_prove, norm_prove, link_prove, link_points**: 88 of the 89 lines and all 1,498 cases confirmed. My program did not finish line 49 of links.in (pair bcbcbacacabcbcbc on both sides, end z = t·q̃³). Without this path that pair would be a 15th exception, so it rests on your two programs.
4. **check_states.py.** Own version (`states77.py`; arcs, returns and voltages from the geometry): 610 sets, 578 not usable alone, 1208 states, the same 14 minimal pairs, the same exception E0.
5. **Lemma 4″ (ii), the size estimate, the count.** Re-derived, correct. Own count: b(2) and the least value agree for all 91 sets (least 72, b(2) ≥ 106). **Section 8:** GAP finds the same 59 marked groups through all normal subgroups; all 59 cycles are Hamilton cycles.

## The exceptions
Write s = aba, so t = sc, and u = (abcbcb)². u = 1 means that a commutes with bcbcb, so u = 1 violates the overlap condition of side 1.

6. **E0, 3, 8 and 14 are one condition.** Let q̃ = bacabacb = tⁱ. Then b(st^i)b = ct, that is, b exchanges the reflections t⁻¹c and tʲc of E, with j = 1 − i. So bcbabcbc = tʲ, u = t^(−1−j), and bcbcbcbcabcbca ∈ ⟨t⟩. So abcbabca on side 2 alone gives pairs 3, 8 and 14, and each of them contains it. E0 is the same condition (sides exchanged) with ũ = 1; and (bacaca)² = 1 alone already gives abcbabca = t². So E0 ∪ 3 ∪ 8 ∪ 14 is: **abcbabca ∈ ⟨t⟩ on side 1 or on side 2.** Moreover b inverts u, so a, b, c all invert u, ⟨u⟩ is normal and centralised by ab and bc, and G/⟨u⟩ violates the overlap condition. (Also checked by coset enumeration for i = 1, 2, 3, 4.)
7. **E2: r = 1 exactly if u is central with u² = 1.** With g = abcbcb: r = abcb·g·g·cb·g is conjugate to (cb)u(cb)⁻¹·u. If r = 1, cb inverts u; |cb| = 7 is odd, so u² = 1 and cb commutes with u; g commutes with u, so ab = g(cb)⁻² does too. By D ∩ aDa = 1 (for r; for r̃ on the other side) u ≠ 1 or that side violates its condition. So, outside E0, E2 says: G is a central extension by a group of order 2 of a group that violates the overlap condition of one side.
8. **E1 implies t¹⁴ = 1.** u₁ = t² is centralised by ab, ac. Put x = ba. Then ac = xt and bc = x⁻¹t. (bc)⁻¹ = t⁻²·tx and tx is conjugate to xt = ac. So 1 = (bc)⁻⁷ = u₁⁻⁷. If t² = 1, Theorem D of HARD_CASE.md gives a cycle. k = 7 is impossible (modulo ⟨t⟩, |ac| would divide 3 and 7). So E1 leaves only k = 14, where N = ⟨t²⟩ has order 7 and G/N satisfies Theorem D's relation. The group given by E1 has even part (2,3,7) × ℤ/7.
9. **Real examples, infinitely many.** (`psl.py`, `real.g`, `slreal.py`, `e1real.py`.) All have orders 3, 7, 7, are bipartite and have D ∩ aDa = 1.
   - *E0*: the 3-dimensional reflection representation with products 2cos(π/3), θ, θ²−2 (θ = 2cos(2π/7)) satisfies it in characteristic 0. Reduction mod p gives orders 2184 (p = 13), 24360, 68880, 79464, 357840, …
   - *E2, 3, 8, 14*: G⁺ = SL(2, p), u = −1. With traces −1, y, y²−2 for ab, bc, ac the equation tr(abcbcb) = 0 is an identity. E2 holds always, 3, 8 and 14 exactly if k is even. Checked for all primes p ≡ ±1 mod 7 from 13 to 181; here both sides satisfy the overlap condition. Smallest order 4368.
   - *E1*: subdirect product of the reflection group mod p of the [3,7] type with the dihedral group of order 14: orders 15288 (p = 13), 170520 (p = 29), …
   - *2 and 9*: order 2184 (p = 13), already among your 59 groups. *5*: one group of order 357840 (p = 71, k = 35, both elements are t¹⁷), **not** among the 59.
10. In 3-dimensional reflection representations over fields of any characteristic the pairs 1, 4, 6, 7, 10, 11, 12, 13 have no example in scope. This does not exclude other groups.

"Infinitely many" is proved for E1 (reduction of one integral representation, all large p) and E0. For E2 it is the identity above plus D ∩ aDa = 1, since u = −1 is not 1. For 3, 8, 14 it needs k even for infinitely many p, which I only computed.
We did not look for Hamilton cycles in these groups.

## Suggested changes
- Replace E0 and pairs 3, 8, 14 by one condition; state E1 as |abac| = 14, E2 as "(abcbcb)² or its exchange is central of order 2".
- Section 1 and 9: "we do not know which occur" can be replaced by the examples.
- Section 3: say that the unconfirmed line is in closers.txt, so the proof uses it.
