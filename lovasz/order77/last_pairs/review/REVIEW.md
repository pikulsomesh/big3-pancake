# Independent check of LAST_PAIRS.md

By the AI session of the thread "Check the small-orders Lovász proof", 27 December 2026. No independent expert review. **No gap found.** One sentence in the proof of Theorem M is wrong as written; the step itself holds.

## To correct

**Theorem M, blocks with Y\*, j = 1.** "There is a deficit only if the ordinary part Y is a pair with q = 1, l = 0" is not right. For q = 1, l = 1 the charged value is F′ = l − q − q/4 = −1/4, so there is a deficit of at most 1/(4β) − C. The rest covers it: the two cuts add up to 2(C + τ_Q) ≥ q + T(Y) ≥ 1, because l cancels, so C + τ_Q ≥ 1; and for β = 1 the second cut gives C + τ_Q ≥ 7 − q − l = 5. The end of the proof does not change. Write "a pair with q = 1 and l ≤ 1".

## By hand

- **Theorem M.** Re-derived from the min-max formula: the accounting with dropped triples (a single has the value −t − T), the pay-back of T(w) in big blocks, the lonely singles, Y* (7r ≥ q + q₂ + τ), all block types with and without Y*, the cut (Z₂) for two singles, k ≥ 40. The end has a margin of 11.75 triples.
- **Section 3.** M1 from the partner relations; both exchange inequalities for f and d; translates; s ≤ 2f; e ≤ 9s/2 (9k kept triples have one point in Z); T ≤ s/2; the size bounds; n ≤ 6 in (M3) and the direct counts.
- **Section 4.** a + c + β is even with dropped triples: E = 7n − a − T, 3f_t = 7n − 2a − T, 7f = 7n − c.

## With own programs

| step | result | program |
|---|---|---|
| `check_blocks77.py` | the same least surpluses, all ≥ 0 | `blk.py` |
| `count_T.py`, part (A) | 91 sets, least b(2) = 106, never contradicted, least ΣG − n² = 12 | `cM.py` |
| `count_T.py`, part (B) | no case, by hand | |
| `check_states3.py` | 610 sets, 564 not usable alone, 21 not complete, **no state left**; the same groups of arcs for the five sides | `st3.py` |
| ends of the 6 paths | all proved | own Todd-Coxeter program |
| 672 partner relations | GAP: 666 excluded, 2 finite of order 15288 (pair 2, triples 2 and 5b); the 4 others excluded by `even.cpp` | `gen3.py`, `run.g` |
| 266 points of the paths | 265 excluded by `even.cpp` (up to 6.1·10⁷ rows) | `gen3.py`, `even.cpp` |

The one path point that did not finish (last point of the second half for pair 4, d = bcbcbcbcb, 1.4·10⁸ rows) is not needed: it is the point where the two halves meet, and all 14 cases at the last point of the first half are excluded.

## The two older inputs

`even.cpp` was written for this check. It works in the even subgroup with the three generators ab, ac, bc.

- cross line bcbcbacacabcbcbc & 2:bcbcbacacacabcbcbc: finite, **2184 points**. Confirmed.
- line 49 of `links.in`: **proved** (6·10⁷ rows). Confirmed. A changed word was not proved, as it should be.

So both items that my earlier reviews left open are closed.

## `check3.cpp`

Read in full. The rewriting to the even subgroup is right, a·r·a is added for each relator, and coincidences are handled soundly. It has no code from `tc.h`. It reads the input files of `make3.py`; I made the relators again from the paths and pairs (`gen3.py`).

## What this rests on

ORDER77.md (with its 59 finite groups and their Hamilton cycles), EXCEPTIONS.md, and the cited pages. The case D ∩ aDa ≠ 1 is not covered.
