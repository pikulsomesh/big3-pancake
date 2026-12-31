import MixedLow.Rank
import ChainsInt.Main

/-! **Lemma F with the constant 300**, and the end for chains with two points on many exploded
hexagons: the condition on the error is `300 err ≤ m²` in both cases. -/

namespace MixedLow

set_option linter.unusedSectionVars false

open Finset Dense DenseSharp ChainsInt

section
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  {pts : L → Finset P} {m : ℕ} {G : Type*} [Group G] [Fintype G] [MulAction G P] [MulAction G L]
  (hG : ∀ (g : G) (l : L) (p : P), g • p ∈ pts (g • l) ↔ p ∈ pts l)
include hG

/-- **Lemma F.** If the error of `Z` is at most `m² / 300`, then there is a function `F` with values
`-1, 0, 1` and sum exactly 1 on every line which is the indicator function of `Z` at all but at most
`m / 51` points. -/
theorem lemmaF [MulAction.IsPretransitive G L] (A : Lines pts m) (hm : 0 < m) (Z : Finset P)
    (hZ : 300 * err pts Z ≤ m * m) :
    ∃ F : P → ℤ, Three F ∧ Exact1 pts F ∧ 51 * (exc F Z).card ≤ m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  obtain ⟨g, h1, h2⟩ := corr_int hG A Z
  set d : P → ℤ := fun p => |g p - m * ind Z p| with hd
  have h2' : ∑ p, d p ^ 2 ≤ 3 * m * err pts Z := by simpa only [hd, sq_abs] using h2
  have d0 : ∀ p, 0 ≤ d p := fun p => abs_nonneg _
  have hline : ∀ l, 10000 * |∑ p ∈ pts l, g p - m| ≤ 1415 * m := fun l => by
    have h3 := h1 l
    rw [← sq_abs] at h3
    have h4 := abs_nonneg (∑ p ∈ pts l, g p - m)
    by_contra! h5
    nlinarith
  have hex : ∀ p, ∃ f : ℤ, (f = -1 ∨ f = 0 ∨ f = 1) ∧ 10000 * |g p - m * f| ≤ 2830 * m := by
    intro p
    -- a line at `p` with small differences at the two other points
    obtain ⟨l, hpl, hl⟩ : ∃ l, p ∈ pts l ∧ 100 * ∑ q ∈ (pts l).erase p, d q ^ 2 ≤ m * m := by
      by_contra! hcon
      have h3 : ∑ l ∈ univ.filter (fun l => p ∈ pts l), ∑ q ∈ (pts l).erase p, d q ^ 2 ≤
          ∑ q, d q ^ 2 := by
        rw [← sum_biUnion]
        · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => sq_nonneg _
        · intro l hl l' hl' hll
          rw [Function.onFun, disjoint_left]
          intro q hq hq'
          exact hll (A.two (ne_of_mem_erase hq) (mem_of_mem_erase hq) (mem_filter.1 hl).2
            (mem_of_mem_erase hq') (mem_filter.1 hl').2)
      have h4 : ∑ _l ∈ univ.filter (fun l => p ∈ pts l), (m * m : ℤ) <
          ∑ l ∈ univ.filter (fun l => p ∈ pts l), 100 * ∑ q ∈ (pts l).erase p, d q ^ 2 :=
        sum_lt_sum_of_nonempty (card_pos.1 (by rw [A.deg p]; exact hm)) fun l hl =>
          hcon l (mem_filter.1 hl).2
      rw [sum_const, A.deg p, ← mul_sum, nsmul_eq_mul] at h4
      have h5 : (m : ℤ) * (300 * err pts Z) ≤ m * (m * m) := mul_le_mul_of_nonneg_left hZ hm'.le
      linarith
    obtain ⟨y, z, hyz, he⟩ : ∃ y z, y ≠ z ∧ (pts l).erase p = {y, z} := by
      refine card_eq_two.1 ?_
      rw [card_erase_of_mem hpl, A.three]
    have hs : ∑ q ∈ pts l, g q = g p + (g y + g z) := by
      rw [← add_sum_erase _ _ hpl, he, sum_pair hyz]
    rw [he, sum_pair hyz] at hl
    have h3 := hline l
    have h4 : 10000 * (d y + d z) ≤ 1415 * m := by
      by_contra! h5
      nlinarith [sq_nonneg (d y - d z), d0 y, d0 z]
    simp only [hd] at h4
    rw [hs] at h3
    refine ⟨1 - ind Z y - ind Z z, ?_, ?_⟩
    · rcases ind_cases Z y with h | h <;> rcases ind_cases Z z with h' | h' <;> simp [h, h']
    · have e : g p - m * (1 - ind Z y - ind Z z) =
          (g p + (g y + g z) - m) - (g y - m * ind Z y) - (g z - m * ind Z z) := by ring
      rw [e]
      have h6 := abs_sub (g p + (g y + g z) - m - (g y - m * ind Z y)) (g z - m * ind Z z)
      have h7 := abs_sub (g p + (g y + g z) - m) (g y - m * ind Z y)
      omega
  choose F hF1 hF2 using hex
  have hF : Exact1 pts F := by
    intro l
    have h3 := hline l
    have h4 : 10000 * |∑ p ∈ pts l, (g p - m * F p)| ≤ 8490 * m := by
      have h5 := abs_sum_le_sum_abs (fun p => g p - m * F p) (pts l)
      have h6 := sum_le_sum fun p (_ : p ∈ pts l) => hF2 p
      rw [← mul_sum, sum_const, A.three, nsmul_eq_mul] at h6
      push_cast at h6; linarith
    rw [sum_sub_distrib, ← mul_sum] at h4
    generalize ∑ p ∈ pts l, F p = x at *
    generalize ∑ p ∈ pts l, g p = y at *
    have h5 : |(m : ℤ) * (x - 1)| < m := by
      have e : (m : ℤ) * (x - 1) = (y - m) - (y - m * x) := by ring
      rw [e]
      have := abs_sub (y - (m : ℤ)) (y - m * x)
      omega
    rw [abs_mul, abs_of_pos hm'] at h5
    have h6 : |x - 1| < 1 := by by_contra! h; nlinarith
    have := Int.abs_lt_one_iff.1 h6
    omega
  refine ⟨F, hF1, hF, ?_⟩
  have h3 : ∀ p ∈ exc F Z, (7170 * m) ^ 2 ≤ 10000 ^ 2 * d p ^ 2 := fun p hp => by
    have h4 := (mem_filter.1 hp).2
    have h5 := hF2 p
    have h6 : (m : ℤ) ≤ |(m : ℤ) * (F p - ind Z p)| := by
      rw [abs_mul, abs_of_pos hm']
      have := Int.one_le_abs (sub_ne_zero.2 h4)
      nlinarith
    have e : (m : ℤ) * (F p - ind Z p) = (g p - m * ind Z p) - (g p - m * F p) := by ring
    have h7 := abs_sub (g p - m * ind Z p) (g p - m * F p)
    rw [e] at h6
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    simp only [hd]
    omega
  have h4 := (sum_le_sum h3).trans (le_of_eq (mul_sum _ _ _).symm)
  rw [sum_const, nsmul_eq_mul] at h4
  have h5 : ∑ p ∈ exc F Z, d p ^ 2 ≤ ∑ p, d p ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => sq_nonneg _
  have h6 : (m : ℤ) * (300 * err pts Z) ≤ m * (m * m) := mul_le_mul_of_nonneg_left hZ hm'.le
  have h7 : (m * m : ℤ) * (51 * (exc F Z).card) ≤ (m * m) * m := by nlinarith
  exact_mod_cast le_of_mul_le_mul_left h7 (by positivity)

/-- **Two points on many exploded lines.** Let the error of `Z` be at most `m² / 300` and
`v ≤ 9.005 m`. Then no two points of one line are each on more than `m / 51` lines whose other points
are outside `Z`. -/
theorem no_two_thin [MulAction.IsPretransitive G L] [MulAction.IsPretransitive G P]
    (A : Lines pts m) (hm : 0 < m) (hv : 1000 * Fintype.card P ≤ 9005 * m) (Z : Finset P)
    (hZ : 300 * err pts Z ≤ m * m) {l₀ : L} {p q : P} (hpq : p ≠ q) (hpl : p ∈ pts l₀)
    (hql : q ∈ pts l₀)
    (hp : m < 51 * (univ.filter fun l => p ∈ pts l ∧ ∀ s ∈ pts l, s ≠ p → s ∉ Z).card)
    (hq : m < 51 * (univ.filter fun l => q ∈ pts l ∧ ∀ s ∈ pts l, s ≠ q → s ∉ Z).card) :
    False := by
  obtain ⟨F, h3, hF, he⟩ := lemmaF hG A hm Z hZ
  have hn := neg_le_exc F Z
  have h4 := neg_empty hG A hm hv h3 hF (by omega)
  have h5 := one_of_lines A hF (p := p) (Z := Z) (by omega)
  have h6 := one_of_lines A hF (p := q) (Z := Z) (by omega)
  have h7 := hF l₀
  have hq' : q ∈ (pts l₀).erase p := mem_erase.2 ⟨hpq.symm, hql⟩
  rw [← add_sum_erase _ _ hpl, ← add_sum_erase _ _ hq', h5, h6] at h7
  have h8 : 0 ≤ ∑ x ∈ ((pts l₀).erase p).erase q, F x := sum_nonneg fun x _ => by
    rcases h3 x with h | h | h
    · have : x ∈ neg F := mem_filter.2 ⟨mem_univ _, h⟩
      rw [h4] at this; simp at this
    · omega
    · omega
  omega

end

end MixedLow
