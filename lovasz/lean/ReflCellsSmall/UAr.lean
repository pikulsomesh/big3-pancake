import Mathlib.Tactic

/-! The arithmetic of a big part without the bag of the curve, for 10 lines at each point. -/

namespace ReflCellsSmall.U

/-- what a part with `w` points of pairs may lose too much -/
def Ex (w : ℕ) : ℕ := if w = 12 then 15 else if w = 10 then 10 else if w = 6 then 10 else if 4 ≤ w then 5 else 0

theorem ar_main {g μ w u D0 D4 R N S W₀ W₁ T : ℕ} (hg : g = 2 ∧ μ = 5) (evw : Even w) (hc : 4 ≤ w + 2 * u)
    (hw : w ≤ 12) (evW : Even W₀) (hW : W₀ + W₁ = w)
    (h0 : D0 ≤ 2 * R) (hR : 2 * R + W₀ * W₀ + W₁ * W₁ ≤ w * (w + u) + 2 * w + T) (hM : 2 * R ≤ (w + u) * (w + u))
    (T1 : T + 2 * u ≤ 2 * u * (w + u)) (T2 : T ≤ 10 * u) (hF : 2 * R + S + 2 * w ≤ 10 * (w + u))
    (hS : 16 * N + D4 ≤ S) (hS8 : w + u ≤ 8 → 16 * N + D4 ≤ S) (h4 : N = 0 → D4 = 0)
    (hz : w + u ≤ 4 → N = 0) (hz4 : w + 2 * u = 4 → R = 0) (hD : μ ∣ D0 + D4) (hD4 : μ ∣ D4) :
    D0 + D4 + 40 ≤ 10 * (w + 2 * u) + Ex w := by
  by_cases hu : 4 ≤ u
  · refine le_trans ?_ (Nat.le_add_right _ _); omega
  obtain ⟨e, rfl⟩ := evw
  obtain ⟨f, rfl⟩ := evW
  obtain ⟨d, rfl⟩ : ∃ d, e = f + d := ⟨e - f, by omega⟩
  obtain rfl : W₁ = d + d := by omega
  have sq : 2 * ((f + d) * (f + d)) + 2 * ((f + d) % 2) ≤ (f + f) * (f + f) + (d + d) * (d + d) := by
    have hf : f ≤ 6 := by omega
    have hd : d ≤ 6 := by omega
    interval_cases f <;> interval_cases d <;> norm_num
  generalize (f + f) * (f + f) = A at *
  generalize (d + d) * (d + d) = B at *
  generalize hE : f + d = e at *
  clear hE hW
  have he : e ≤ 6 := by omega
  push Not at hu
  have hNN : N = 0 ∨ 1 ≤ N := by omega
  obtain ⟨rfl, rfl⟩ := hg
  unfold Ex
  rcases hNN with hN | hN <;> interval_cases e <;> interval_cases u <;> norm_num at * <;> omega

/-- The parts together. -/
lemma Ex_le {w : ℕ} (h : w ≤ 12) (hw : Even w) : 3 * Ex w ≤ 5 * w ∧ 5 ∣ Ex w := by
  obtain ⟨e, rfl⟩ := hw
  have : e ≤ 6 := by omega
  interval_cases e <;> decide

end ReflCellsSmall.U
