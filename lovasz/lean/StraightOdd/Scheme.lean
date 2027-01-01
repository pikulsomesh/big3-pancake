import StraightOdd.Arith

/-! The losses (`SHORT_ABAC.md`, section 5): one scheme if no part is big and one if there is a big
part. -/

namespace StraightOdd

lemma lowcap {n s p : ℕ} (h5 : 5 ≤ n) (hodd : n % 2 = 1) (hz : 3 ≤ s + p) (hp : 2 * p ≤ n) {c : ℚ}
    (hc : 1 ≤ c) (hlast : 2 * p + 1 = n → s ≤ 2 → (n + 3 : ℚ) / 2 - (if s = 0 then 0 else 1) ≤ c)
    (hrest : ¬ (2 * p + 1 = n ∧ s ≤ 2) → (p : ℚ) ≤ c) : lowA n s p ≤ c ∨ capA n s p ≤ c := by
  have hn : (5 : ℚ) ≤ n := by exact_mod_cast h5
  have hp0 : (0 : ℚ) ≤ p := by positivity
  unfold lowA capA
  by_cases h4 : 4 ≤ s
  · right
    have h4' : (4 : ℚ) ≤ s := by exact_mod_cast h4
    nlinarith
  by_cases hl : 2 * p + 1 = n
  · have hl' : (n : ℚ) = 2 * p + 1 := by rw [← hl]; push_cast; ring
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
    · left; have := hlast hl (by norm_num); refine le_trans ?_ this; rw [hl']; norm_num; nlinarith
    · left; have := hlast hl (by norm_num); refine le_trans ?_ this; rw [hl']; norm_num; nlinarith
    · left; have := hlast hl (by norm_num); refine le_trans ?_ this; rw [hl']; norm_num; nlinarith
    · right; rw [hl']; push_cast; linarith
  · have hr := hrest fun h => hl h.1
    have h3 : (2 * p + 3 : ℚ) ≤ n := by exact_mod_cast (by omega : 2 * p + 3 ≤ n)
    left
    refine le_trans ?_ hr
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
    · have h1 : (3 : ℚ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
      push_cast; nlinarith
    · have h1 : (2 : ℚ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
      push_cast; nlinarith
    · have h1 : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
      push_cast; nlinarith
    · push_cast; nlinarith

/-- The losses if no part is big. `g` is the loss of a single heavy vertex. -/
def sch1 (n : ℕ) (g : ℚ) (h5 : 5 ≤ n) (hodd : n % 2 = 1) (g1 : 1 ≤ g) (g2 : g ≤ 2) : Scheme n where
  γ := g
  μ := (n - g) / (2 * n - 2)
  θ := 1 / 4
  pr p := if p = 2 then 4 else g * p
  ls s p := 19 / 10 * p
  γ0 := by linarith
  γn := by have : (5 : ℚ) ≤ n := by exact_mod_cast h5
           linarith
  hμ := by
    have : (5 : ℚ) ≤ n := by exact_mod_cast h5
    exact div_mul_cancel₀ _ (by linarith)
  θ0 := by norm_num
  θ1 := by norm_num
  pr0 p := by split_ifs <;> positivity
  ls0 s p := by positivity
  lsA s p hz hp := by
    have hn : (5 : ℚ) ≤ n := by exact_mod_cast h5
    have hp0 : (0 : ℚ) ≤ p := by positivity
    by_cases h0 : p = 0
    · subst h0
      unfold lowA capA
      by_cases h4 : 4 ≤ s
      · right
        have h4' : (4 : ℚ) ≤ s := by exact_mod_cast h4
        push_cast; nlinarith
      · left
        have : s = 3 := by omega
        subst this; norm_num; linarith
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    refine lowcap h5 hodd hz hp (by linarith) (fun h h' => ?_) fun _ => by linarith
    have hl' : (n : ℚ) = 2 * p + 1 := by rw [← h]; push_cast; ring
    have h2 : (2 : ℚ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    split_ifs with h3
    · have h2 : (3 : ℚ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
      rw [hl']; linarith
    · rw [hl']; linarith

/-- The losses if there is a big part. -/
def sch2 (n : ℕ) (g b θ : ℚ) (h5 : 5 ≤ n) (hodd : n % 2 = 1) (g1 : 1 ≤ g) (g2 : g ≤ 2) (b0 : 0 ≤ b)
    (t0 : 0 ≤ θ) (t1 : θ ≤ 1 / 2) : Scheme n where
  γ := g
  μ := (n - g) / (2 * n - 2)
  θ := θ
  pr p := if p = 2 then b else g * p
  ls s p := if 2 * p + 1 = n ∧ s ≤ 2 then (n + 3) / 2 - (if s = 0 then 0 else 1) else g * p
  γ0 := by linarith
  γn := by have : (5 : ℚ) ≤ n := by exact_mod_cast h5
           linarith
  hμ := by
    have : (5 : ℚ) ≤ n := by exact_mod_cast h5
    exact div_mul_cancel₀ _ (by linarith)
  θ0 := t0
  θ1 := t1
  pr0 p := by split_ifs <;> positivity
  ls0 s p := by
    have hn : (5 : ℚ) ≤ n := by exact_mod_cast h5
    split_ifs <;> first | positivity | linarith
  lsA s p hz hp := by
    have hn : (5 : ℚ) ≤ n := by exact_mod_cast h5
    have hp0 : (0 : ℚ) ≤ p := by positivity
    by_cases h0 : p = 0
    · subst h0
      rw [ite_eq_right (by omega)]
      unfold lowA capA
      by_cases h4 : 4 ≤ s
      · right
        have h4' : (4 : ℚ) ≤ s := by exact_mod_cast h4
        push_cast; nlinarith
      · left
        have : s = 3 := by omega
        subst this; norm_num; linarith
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    split_ifs with h3 h4
    · exact lowcap h5 hodd hz hp (by linarith) (fun _ _ => by rw [ite_eq_left h4]) fun h => absurd h3 h
    · exact lowcap h5 hodd hz hp (by linarith) (fun _ _ => by rw [ite_eq_right h4]) fun h => absurd h3 h
    · exact lowcap h5 hodd hz hp (by nlinarith) (fun h h' => absurd ⟨h, h'⟩ h3) fun _ => by nlinarith

end StraightOdd
