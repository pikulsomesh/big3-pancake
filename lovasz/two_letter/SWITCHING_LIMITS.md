# Statement (A) needs more than connectivity

**Status.** Notes by an AI session, 26 December 2026. The lemma has a short proof and was tested on 1,500 random systems. Nobody else has checked it. The examples are found by computer.

An *abstract system* has n hexagons, whose 6n corners are joined in pairs by strands. Every hexagon is set to one of its two perfect matchings. It is *consistent* if all strands can be directed so that directions alternate around every hexagon. In a consistent system the parity of the number of cycles is the same for all settings.

## 1. A ring with exactly one letter aba gives nothing beyond parity

**Lemma.** Let Γ be consistent except for two strands: x₁x₂ joins two starting corners and y₁y₂ joins two end corners. Let Γ₁ have x₁y₁, x₂y₂ instead, and Γ₂ have x₁y₂, x₂y₁. Both are consistent, with opposite parity. Let Γ′ be the one with an odd number of cycles. Then a setting leaves one cycle in Γ exactly if it leaves one cycle in Γ′.

*Proof.* Fix a setting and remove the two strands. There remain two directed paths from y₁, y₂ to x₁, x₂, and some cycles, say k. Γ has k + 1 cycles. One of Γ₁, Γ₂ closes the paths to one cycle and the other to two, so they have k + 1 and k + 2 cycles. This gives the opposite parity. If Γ has one cycle, then k = 0 and Γ′ has 1 cycle, as 2 is even. If Γ′ has one cycle, then k = 0, as k + 2 ≥ 2. ∎

A ring hexagon with letter a or b keeps directions, and one with letter aba makes one strand of each bad kind (table in CONNECTED.md, section 7). So for rings with |T| = 1, case "inconsistent" of (A) is the same as case "consistent and odd".

## 2. Connectivity is not enough

A cut is the number of strands that leave a set of hexagons. Systems below have all cuts ≥ 6, so no strand joins a hexagon to itself unless stated. They were found by a search that reduces the number of settings with one cycle; all 2ⁿ settings were tried.

- **Consistent and odd:** no failure found for n = 4, 5. For n = 6 and n = 8 almost every run of the search ends in a system with no one-cycle setting (3 cycles at best).
- **Inconsistent:** failures for every n from 4 to 9 (none found for n = 3), also when two neighbouring strands never lead to two neighbouring corners (tried for n = 5, 6, 8, 9). Many of them have only two bad strands, as in the lemma.

So (A) is false for abstract systems with all cuts ≥ 6, at all sizes where the search looked hard, and there is no sign that it becomes true for large n. A proof has to use the group: long faces, or the min-max formula together with symmetry, as in PROOF.md. "Finitely many small exceptions" is not a purely combinatorial fact.

Example, n = 6, consistent, odd, 3 cycles at best (h.i is corner i of hexagon h; settings are 01|23|45 and 12|34|50):
0.0-4.3 0.1-2.2 0.2-1.5 0.3-1.4 0.4-2.1 0.5-4.4 1.0-5.1 1.1-3.2 1.2-3.1 1.3-5.0 2.0-5.3 2.3-5.4 2.4-3.3 2.5-3.0 3.4-4.1 3.5-4.0 4.2-5.5 4.5-5.2

Programs: `abstract_general.cpp`, `abstract_consistent.cpp` (arguments: n, seconds, seed, smallest cut).
