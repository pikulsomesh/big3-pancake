import PancakeBounds.ShortBlocksData
import PancakeBounds.ShortBlocksData1
import PancakeBounds.ShortBlocksData2
import PancakeBounds.ShortBlocksData3
import PancakeBounds.ShortBlocksData4

/-!
# Every block of at most 7 pancakes, repeated any number of times, needs at most `5/4` flips per pancake

`short_cost`: for every stack `s` of `n ≤ 7` pancakes and every `k`, the stack of `k` copies of `s` (each on larger pancakes than the one
before) is sorted in at most `(5/4) k n + 27` flips. So for large `k` these stacks stay below `4/3` per pancake by a fixed share. `short_best` says the
same for the largest rate `best n`.

This is about repeating stacks with short blocks only. It says nothing about other stacks, and a bound below `4/3` for all stacks is open.
-/

namespace Pancake.Rate

open Pancake.FT.Scat (cost)

theorem mem_part {s : List ℕ} (h : s ∈ perms 7) : ∃ i < 24, s ∈ part i := by
  obtain ⟨u, hu, hs⟩ := List.mem_flatMap.1 h
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hu
  have hl : (perms 6).length = 720 := by decide +kernel
  have hm' : m < 720 := lt_of_lt_of_eq hm hl
  refine ⟨m / 30, by omega, List.mem_flatMap.2 ⟨_, ?_, hs⟩⟩
  have h1 : m % 30 < (((perms 6).drop (30 * (m / 30))).take 30).length := by
    rw [List.length_take, List.length_drop, hl]; omega
  have h2 := List.getElem_mem h1
  rw [List.getElem_take, List.getElem_drop] at h2
  simpa only [Nat.div_add_mod] using h2

/-- every block of at most 7 pancakes has a good sorting of a few copies -/
theorem short_good {n : ℕ} (h0 : 0 < n) (h7 : n ≤ 7) {s : List ℕ} (hs : s.Perm (List.range n)) : ∃ e, good n s e = true := by
  have h := mem_perms hs
  interval_cases n
  · exact chk_mem short1_ok s h
  · exact chk_mem short2_ok s h
  · exact chk_mem short3_ok s h
  · exact chk_mem short4_ok s h
  · exact chk_mem short5_ok s h
  · exact chk_mem short6_ok s h
  · obtain ⟨i, hi, h⟩ := mem_part h
    interval_cases i
    · exact chk_mem seven0_ok s h
    · exact chk_mem seven1_ok s h
    · exact chk_mem seven2_ok s h
    · exact chk_mem seven3_ok s h
    · exact chk_mem seven4_ok s h
    · exact chk_mem seven5_ok s h
    · exact chk_mem seven6_ok s h
    · exact chk_mem seven7_ok s h
    · exact chk_mem seven8_ok s h
    · exact chk_mem seven9_ok s h
    · exact chk_mem seven10_ok s h
    · exact chk_mem seven11_ok s h
    · exact chk_mem seven12_ok s h
    · exact chk_mem seven13_ok s h
    · exact chk_mem seven14_ok s h
    · exact chk_mem seven15_ok s h
    · exact chk_mem seven16_ok s h
    · exact chk_mem seven17_ok s h
    · exact chk_mem seven18_ok s h
    · exact chk_mem seven19_ok s h
    · exact chk_mem seven20_ok s h
    · exact chk_mem seven21_ok s h
    · exact chk_mem seven22_ok s h
    · exact chk_mem seven23_ok s h

/-- **`k` copies of a block of `n ≤ 7` pancakes are sorted in at most `(5/4) k n + 27` flips.** -/
theorem short_cost {n : ℕ} (h7 : n ≤ 7) {s : List ℕ} (hs : s.Perm (List.range n)) (k : ℕ) :
    4 * cost (k * n) (copies n s k) ≤ 5 * (k * n) + 108 := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · have := cost_le (sortsIn_two_mul _ _ (copies_perm hs k))
    omega
  · obtain ⟨e, he⟩ := short_good h0 h7 hs
    exact good_cost hs he k

/-- the same as an explicit list of flips -/
theorem short_sorts {n : ℕ} (h7 : n ≤ 7) {s : List ℕ} (hs : s.Perm (List.range n)) (k : ℕ) :
    ∃ ks : List ℕ, 4 * ks.length ≤ 5 * (k * n) + 108 ∧ flips ks (copies n s k) = List.range (k * n) := by
  obtain ⟨ks, h1, h2⟩ := cost_spec (copies_perm hs k)
  have := short_cost h7 hs k
  exact ⟨ks, by omega, h2⟩

theorem short_rate {n : ℕ} (h7 : n ≤ 7) {s : List ℕ} (hs : s.Perm (List.range n)) : rate n s ≤ 5 / 4 * n := by
  refine rate_le hs (C := 27) fun k => ?_
  have h : ((4 * cost (k * n) (copies n s k) : ℕ) : ℝ) ≤ ((5 * (k * n) + 108 : ℕ) : ℝ) := Nat.cast_le.2 (short_cost h7 hs k)
  push_cast at h
  linarith

/-- **the largest rate of a block of `n ≤ 7` pancakes is at most `5/4` per pancake** -/
theorem short_best {n : ℕ} (h7 : n ≤ 7) : best n ≤ 5 / 4 * n := by
  obtain ⟨s, hs, h⟩ := exists_best n
  exact h ▸ short_rate h7 hs

end Pancake.Rate
