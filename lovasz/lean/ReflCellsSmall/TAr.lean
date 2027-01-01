import Mathlib.Tactic

/-! The arithmetic of a big part without the bag of the curve, for 12 lines at each point. -/

namespace ReflCellsSmall.T

/-- what a part with `w` points of pairs may lose too much -/
def Ex (w : ℕ) : ℕ := if w = 6 then 4 else 0

theorem ar_main {g μ w u D0 D4 R N S W₀ W₁ T : ℕ} (hg : g = 2 ∧ μ = 6 ∨ g = 3 ∧ μ = 4) (evw : Even w) (hc : 4 ≤ w + 2 * u)
    (hw : w + 4 ≤ 4 * g) (hW : W₀ + W₁ = w)
    (h0 : D0 ≤ 2 * R) (hR : 2 * R + W₀ * W₀ + W₁ * W₁ ≤ w * (w + u) + 2 * w + T) (hM : 2 * R ≤ (w + u) * (w + u))
    (T1 : T + 2 * u ≤ 2 * u * (w + u)) (T2 : T ≤ 12 * u) (hF : 2 * R + S + 2 * w ≤ 12 * (w + u))
    (hS : 24 * N + D4 ≤ S) (hS8 : w + u ≤ 8 → 32 * N + D4 ≤ S) (h4 : N = 0 → D4 = 0)
    (hz : w + u ≤ 4 → N = 0) (hz4 : w + 2 * u = 4 → R = 0) (hD : μ ∣ D0 + D4) :
    D0 + D4 + 48 ≤ 12 * (w + 2 * u) + Ex w := by
  by_cases hu : 4 ≤ u
  · refine le_trans ?_ (Nat.le_add_right _ _); omega
  obtain ⟨e, rfl⟩ := evw
  have sq : 2 * (e * e) ≤ W₀ * W₀ + W₁ * W₁ := by
    zify at hW ⊢; nlinarith [sq_nonneg ((W₀ : ℤ) - W₁), hW, congrArg (fun x : ℤ => x * x) hW]
  generalize W₀ * W₀ = A at *
  generalize W₁ * W₁ = B at *
  have he : e ≤ 4 := by omega
  push Not at hu
  have hNN : N = 0 ∨ 1 ≤ N := by omega
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : e ≤ 2 := by omega
    unfold Ex
    rcases hNN with hN | hN <;> interval_cases e <;> interval_cases u <;> norm_num at * <;> omega
  · unfold Ex
    rcases hNN with hN | hN <;> interval_cases e <;> interval_cases u <;> norm_num at * <;> omega

end ReflCellsSmall.T
