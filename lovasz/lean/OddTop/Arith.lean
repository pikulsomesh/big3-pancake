import Mathlib.Tactic

/-! The arithmetic for `OddTop.Count`. `a` is the number of darts of the set `A` around the seven hexagons,
`x` the cost of its other classes, `c` the number of edges that leave it, `n` the number of classes behind
these edges. A class behind has cost `k`, `e` edges to the rest and `r` darts. -/

namespace OddTop

/-- The facts about `A`. -/
structure SizeA (a x c : ℕ) : Prop where
  h5 : 5 * a ≤ 105 + 21 * x
  h12 : a % 12 = (21 + x) % 12
  hx : x % 3 = 0
  hx15 : x ≤ 15
  le : 21 + x ≤ a
  runs : c ≤ 9 → a ≤ c * (c - 2)
  c0 : x = 0 → 9 ≤ c
  c3 : x = 3 → 8 ≤ c

variable {a x c : ℕ}

lemma SizeA.not_one (S : SizeA a x c) (h : 3 * c + x ≤ 21) : False := by
  obtain ⟨h5, h12, hx, hx15, le, runs, c0, c3⟩ := S
  have hc : c ≤ 7 := by omega
  have := runs (by omega)
  interval_cases c <;> omega

/-- Two classes: the count is exact, and `A` is small. -/
lemma SizeA.two (S : SizeA a x c) (h : 3 * c + x ≤ 27) : 3 * c + x = 27 ∧
    (x = 0 ∧ a = 21 ∨ x = 3 ∧ a = 24 ∨ x = 6 ∧ a = 27) := by
  obtain ⟨h5, h12, hx, hx15, le, runs, c0, c3⟩ := S
  have hc : c ≤ 9 := by omega
  have := runs hc
  interval_cases c <;> omega

/-- At least three classes: `A` is in a small ball. -/
lemma SizeA.three (S : SizeA a x c) {n k e r l : ℕ} (hn : 3 ≤ n) (h : 3 * c + x ≤ 15 + 6 * n)
    (h3 : 3 * (n - 1) + x ≤ 15) (hk : 2 * k + x ≤ 15) (he : 3 * e ≤ k + 6) (h0 : 3 ≤ k)
    (hr : r ≤ 2 * e * (2 * e - 2)) (hl : 6 * (l + 1) ≤ r + 3 * e) :
    ∃ j, a ≤ 21 + 3 * j ∧ 2 + j + 1 + l + 1 ≤ 15 := by
  obtain ⟨h5, h12, hx, hx15, le, runs, c0, c3⟩ := S
  have hx9 : x ≤ 9 := by omega
  refine ⟨(a - 21 + 2) / 3, by omega, ?_⟩
  have he4 : e ≤ 4 := by omega
  by_cases h9 : x = 9
  · have hc : c ≤ 8 := by omega
    have := runs (by omega)
    interval_cases c <;> interval_cases e <;> omega
  · interval_cases e <;> omega

/-- A class with sites and no cost is a pair of neighbours. -/
lemma zero_cost {q s e v : ℕ} (h : v = q + 3 * s) (hv : v % 12 = 0) (he : 3 * e ≤ 6) (hs : s ≤ e)
    (s0 : 0 < s) (hq : q ≤ 2 * e * (2 * e - 2)) (hq3 : q % 3 = 0) (q0 : 0 < q) : q = 6 ∧ s = 2 := by
  have : e ≤ 2 := by omega
  interval_cases e <;> omega

end OddTop
