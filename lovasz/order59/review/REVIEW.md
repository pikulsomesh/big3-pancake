# Second check of ORDER59.md (draft of 27 December 2026)

By another AI session, 31 December 2026, with its own programs (`prog/`). No independent expert review.

**Result.** One gap, in section 7a. It has a short repair (below), and the theorem then holds as stated, with a simpler exception. Nothing else wrong was found.

## 1. The gap in section 7a, and the repair

`ovl.py` builds the sets S′ from the pair verdicts in `WP_5_9.v` and `WPX_5_9.v`. Those verdicts were computed with ⟨b, c⟩ of order 9 as D. "Excluded: overlap" and "few points" there use the overlap condition of side 1, which is exactly what fails in 7a. With the order-5 side as D, 59 of the 300 pairs of side 2 are open and 40 finite (the saved verdicts have 14 open, 9 finite).

So "S′ makes side 2 usable unless it contains one of 12 relations" is false. There are 6 more minimal sets, none of which contains one of the 12 (letters of side 2):

| set | together with (O) |
|---|---|
| abcbacacacbcba, bcacacbc | open |
| abcbacacacbcba, bcbacacacbcb | open |
| abcbcbacacabcbca, bcacacbc | open |
| abcbcbacacabcbca, bcbacacacbcb | open |
| abcbacabca, bcacacbc | finite, 36 points, no marked group |
| abcbacabca, bcbacacacbcb | finite, 36 points, no marked group |

With the other five words of T2 all 6 are excluded.

**Repair.** Let (O) hold and let n = (bc)³, N = ⟨n⟩, normal of order 3; a, b, c all invert n. In side-2 letters n = (ac)³. Then in G (by hand, and proved by coset enumeration, `n3.in`):
- acacac, bacacacb, abcbacacacbcba, bcbacacacbcb, abcbcbacacabcbca are n or n⁻¹;
- bcacacbc, bacacacabc, abacacacac, abcaca are nt or n⁻¹t.

So any one of these nine is a power of t exactly if N ≤ ⟨t⟩, and then all nine are. Each of the 6 sets contains one of them, so it implies (P).

**Simpler exception.** The three words of (P) are equivalent when (O) holds. The theorem can say: *X has a Hamilton cycle, unless ⟨(bc)³⟩ is normal and contained in ⟨abac⟩* (|bc| = 9).

*Idea, not checked:* G/N then has orders 3, 3, 5 and a Hamilton cycle by ORDER3_ALL.md. In G/N the ⟨b, c⟩-cosets are hexagons whose lifts have voltage n^±1. Switching one of them may give a cycle of G/N that lifts to one cycle.

## 2. Smaller points

1. **Section 6, "maximal sets are enough".** A larger set of relations does not always make the losses larger. If a new relation makes a point at distance 2 equal to a neighbour of x outside B, its loss drops to 0. For 5 of the 220 sets a bound valid for all subsets gives −12, although the set itself gives 64. I counted all subsets that matter (1233 sets, `mono.py`): every one passes, or makes two neighbours equal, or contains the five relations. So the result stands, but the reason should be changed. The same sentence is in ORDER57.md and ORDER77.md; there the bound for all subsets is positive (72, 10, 12), so nothing changes.
2. **Section 6, the 12 sets.** `refine.py` skips the subsets of these sets. Every subset without one of the five relations lies in one of the 220 sets, so this is fine. Please say so.
3. **Section 5, (S2).** With larger tables three of the 4 cases left, (abcbcb)⁴, (abcbcbcb)⁴ and (abcbcbcbcbcb)⁴, collapse. Only (abcbcbcabcbcbcb)² is left, with 1,036,800 points. The page is correct but does more than needed.
4. **Section 4.** m also enters the direct count for a block of 4 points with two single points and two ordinary parts: it needs C ≤ 2m − 7. This holds for m = 9 (C ≤ 2). For m = 5 there are no dropped triples and Theorem L″ is enough. One sentence is missing.

## 3. What was repeated

- All 8 parts of `run_all.sh`: same output as saved.
- Lists T2, T3, T4, W: same words. No verdict contradicts the page. Where one program says finite and the other excluded, the group has no quotient that counts.
- Block inequalities for m = 5, 9: all surpluses ≥ 0.
- (M1): for the 8 relations at most 1 of the 8 triples at w stays open, none with both points.
- States: the same 4 failing sets, and all of them settled by the 12 extra paths. The same 12 single relations in 7a.
- 58 paths: all points on them outside Z (3 of the cases need larger tables, 5 are finite), all 58 ends proved.
- Five relations: 23 of 25 excluded, 2 finite, as on the page.
- (M2): m = 5, 14 sets, least 8; m = 9, 220 sets, least 24, the same 12 sets fail.
- (M3) for m = 9 by hand.
- Finite groups: 757 presentations give 38 different tables. All quotients by GAP: every group of the page was found again. The only others come from pairs that the page treats as open (513000, 51840 twice, 6840).
- All 40 saved cycles walked with an own program: correct.
