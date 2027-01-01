import PancakeBounds.Sums

/-!
# What is missing for convergence of `P n / n`

* `GroupsAdd` is an open statement, not a theorem: `k` groups of `m` pancakes can cost almost `k * P m` flips in one stack.
* `P_converges_iff`: `P n / n` converges exactly when `GroupsAdd` is true.
* `groups_third`: what `Sums.lean` gives in the same form. It has a third of the waste in place of all of it, and `P₀` in place of `P`.
-/

namespace Pancake.Sums
open Pancake.Rate
open Pancake.FT.Scat (cost)
open Filter Topology

/-- **Open, not proved here.** For every `ε` there is a `C` such that `k * P m ≤ P (k * m) + ε * k * m + C * k` for all `k` and `m`. -/
def GroupsAdd : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k m : ℕ, k * (P m : ℝ) ≤ P (k * m) + ε * (k * m) + C * k

/-- a sequence with limit `a` is `a n` up to `ε n` and a constant -/
theorem close_of_tendsto {u : ℕ → ℝ} {a ε : ℝ} (h : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 a)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |u n - a * n| ≤ ε * n + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((h.eventually_const_lt (show a - ε < a by linarith)).and (h.eventually_lt_const (show a < a + ε by linarith)))
  have h0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), |u n - a * n| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_, h0, fun n => ?_⟩
  have h1 : 0 ≤ ε * n := by positivity
  rcases le_or_gt n N with hn | hn
  · have h2 : |u n - a * n| ≤ ∑ n ∈ Finset.range (N + 1), |u n - a * n| :=
      Finset.single_le_sum (f := fun n : ℕ => |u n - a * n|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    linarith
  · obtain ⟨h2, h3⟩ := hN n hn.le
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
    rw [lt_div_iff₀ hn'] at h2
    rw [div_lt_iff₀ hn'] at h3
    rw [abs_le]
    constructor <;> linarith

/-- **Exactly what is missing.** `P n / n` converges if and only if `GroupsAdd` is true. -/
theorem P_converges_iff : (∃ a : ℝ, Tendsto (fun n : ℕ => (P n : ℝ) / n) atTop (𝓝 a)) ↔ GroupsAdd := by
  constructor
  · rintro ⟨a, h⟩ ε hε
    obtain ⟨C, hC, h1⟩ := close_of_tendsto h (half_pos hε)
    refine ⟨2 * C, fun k m => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 := (abs_le.1 (h1 m)).2
      have h3 := (abs_le.1 (h1 (k * m))).1
      push_cast at h3
      have h4 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hk')
      have h5 : C ≤ C * k := le_mul_of_one_le_right hC hk'
      linarith
  · intro h
    have key : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℕ, 0 < m → (P m : ℝ) / m ≤ liminf (fun n : ℕ => (P n : ℝ) / n) atTop + ε + C / m := by
      intro ε hε
      obtain ⟨C, hC⟩ := h ε hε
      refine ⟨C, fun m hm => ?_⟩
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      set b : ℝ := (P m : ℝ) / m - ε - C / m with hb
      have hmb : m * b = P m - ε * m - C := by rw [hb]; field_simp
      suffices h1 : b ≤ liminf (fun n : ℕ => (P n : ℝ) / n) atTop by linarith
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      refine le_liminf_of_le (isCoboundedUnder_ge_of_le _ P_div_le) ((ev_lt (C := |m * b|) (fun N => ?_) ha).mono fun _ h => h.le)
      have h1 := hC (N / m) m
      have h2 : (P (N / m * m) : ℝ) ≤ P N := by exact_mod_cast P_mono (Nat.div_mul_le_self N m)
      have h3 : (N : ℝ) ≤ m * (((N / m : ℕ) : ℝ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ N hm).le
      have h4 : m * ((N / m : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N m
      have h5 : ((N / m : ℕ) : ℝ) * (m * b) ≤ P N := by rw [hmb]; linarith
      rcases le_total 0 b with h6 | h6
      · have h7 := mul_le_mul_of_nonneg_right h3 h6
        have h8 := le_abs_self (m * b)
        linarith
      · have h7 := mul_le_mul_of_nonpos_right h4 h6
        have h8 := abs_nonneg (m * b)
        linarith
    refine ⟨_, tendsto_of_le_liminf_of_limsup_le le_rfl (le_of_forall_pos_le_add fun ε hε => ?_) (isBoundedUnder_of ⟨2, P_div_le⟩)
      (isBoundedUnder_of ⟨0, fun n => by positivity⟩)⟩
    obtain ⟨C, hC⟩ := key (ε / 2) (half_pos hε)
    refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) fun n => by positivity) ?_
    have h1 : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
    filter_upwards [h1.eventually_lt_const (half_pos hε), eventually_gt_atTop 0] with n h2 h3
    linarith [hC n h3]

/-- **What is proved.** The missing inequality with a third of the waste in place of all of it, and `P₀` in place of `P`. -/
theorem groups_third {ε : ℚ} (hε : 0 < ε) : ∃ C : ℚ, ∀ k m : ℕ, k * ((P₀ m : ℚ) + 2 * m) ≤ 3 * P (k * m) + ε * (k * m) + C * k := by
  obtain ⟨C, h⟩ := pile_cost hε
  refine ⟨max C 0 + 9, fun k m => ?_⟩
  have hC := mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg (α := ℚ) k)
  have hC' := mul_nonneg (le_max_right C 0) (Nat.cast_nonneg (α := ℚ) k)
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  rcases exists_P₀ m with ⟨s, hs, h1, h2⟩ | h1
  · obtain rfl : s.length = m := by simpa using hs.length_eq
    have h3 := h (List.replicate k s) fun t ht => by rw [List.eq_of_mem_replicate ht]; exact hs
    have h4 : (copies s.length s k).length = k * s.length := by simpa using (copies_perm hs k).length_eq
    rw [List.map_replicate, List.sum_replicate, pile_replicate, h4, List.length_replicate, nsmul_eq_mul, h2] at h3
    have h5 : (cost (k * s.length) (copies s.length s k) : ℚ) ≤ P (k * s.length) := by exact_mod_cast cost_le_P (copies_perm hs k)
    have h6 : (breaks s : ℚ) = s.length - 1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast h1
    rw [h6] at h3
    push_cast at h3
    linarith
  · have h2 : k * m ≤ P (k * m) + 3 * k := by
      rcases Nat.eq_zero_or_pos k with rfl | h3
      · simp
      · by_cases h4 : 4 ≤ k * m
        · exact (le_P_self _ h4).trans (Nat.le_add_right _ _)
        · omega
    have h3 : (k : ℚ) * m ≤ P (k * m) + 3 * k := by exact_mod_cast h2
    have h4 : 0 ≤ ε * (k * m) := by positivity
    have h5 : (0 : ℚ) ≤ k * m := by positivity
    rw [h1, Nat.cast_zero]
    linarith

end Pancake.Sums
