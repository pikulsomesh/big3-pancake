# Independent check of EXCEPTIONS.md

By the AI session of the thread "Check the small-orders Lovász proof", 27 December 2026. No independent expert review. **No gap found.** The five open pairs are 1, 2, 4, 6 and 7, as claimed.

## By hand

- **Theorem L″**: re-derived from LOOP.md, section 3, and PROOF.md, sections 5 to 7, for all block types with j = 0 and j = 1 and for the part Y*. Holds.
- **Theorem S**: the lift from Q = G/N, the parity of v(Q), the case N ∩ D ≠ 1, the infinite family in condition 2 and the reductions of E0, E1, E2 and pairs 3, 8, 14. Holds.
- **Section 5, (a) to (d)**: holds, also for components that E does not map to themselves.

## By computer, with own programs

| step | result | program |
|---|---|---|
| `check_states2.py` | same 610 sets, same 5 minimal open pairs | `st2.py` |
| relations: T3 and T4 words, T2 words, 2 triples, 308 path points (1,984 in all) | same verdicts in GAP; the finite groups have orders 336, 1008, 2184, 2352, 15288, 21504 | `gen.py`, `run.g`, `runD.g`, `gap_verdicts*` |
| the 17 finite groups and all quotients | the same six groups | `quot.g` |
| condition 2 for these six and for order 24360 | least value 7 over **all** B; T₂ = 10 for order 336, otherwise 2 | `cut.cpp` |
| `count_small.py` | b(2) = 155, least ΣG − n² = 154 (3,713 cases, since my size estimate allows n ≤ 18) | `small.py` |
| Theorem S, Q itself | Hamilton cycles walked: orders 2184 (three), 24360 (three), 68880 (one; a second one by the improved search) | `testS.py`, `loop2.cpp` |
| Theorem S, lifted by N of order 2 and 7 | Hamilton cycles walked: orders 4368, 48720 (three each, sides exchanged), 2352, 15288, 170520 | `testL.py` |
| Pair 5, order 357840, k = 35 | conditions hold on both sides; forest found and a Hamilton cycle walked through all 357,840 elements on side 1 | `test5.py`, `loop2.cpp`, `g5.log` |
| parity statement (b) | holds for all 43 loops tested where it applies | `scan.py`, `scan.log` |

## Remarks

1. `loopcheck.cpp` takes the least cut only between two points of a common triple. It would miss a set B with no crossing triple, that is a U that is not connected. In the six groups U is connected (`cut.cpp` separates one fixed point from every other point), so the result stands. Better print the number of components too.
2. Theorem S: say that ab ∈ N is impossible because it would give ac = 1 in the quotient.
3. In all 108 loops of `scan.py` U was connected. So the case of several components in (b) to (d) is checked by hand only.
4. Two inputs from ORDER77.md are still needed and were not confirmed by my programs: line 49 of `in/links.in`, and the closers pair bcbcbacacabcbcbc with 2:bcbcbacacacabcbcbc. Without either one, one more pair stays open (six instead of five).
