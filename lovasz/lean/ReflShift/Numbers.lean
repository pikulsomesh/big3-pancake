import ReflShift.Count
import ReflFinal.Bound

/-! The check of the numbers: `C · N ≤ g` for the number `N` of classes. -/

namespace ReflShift

open ReflEv (kinds)
open Finset

def L3 : List ℕ := [60, 84, 120, 132, 140, 156, 168, 180, 204, 210, 220, 228, 240, 252, 260, 264, 276,
    280, 300, 308, 312, 330, 336, 340, 348, 360, 364, 372, 380]

/-- The check for `g = τ u < M`, except `g = x`. -/
def Chk (C T M x : ℕ) (L : List ℕ) : Prop :=
  ∀ τ ∈ L, ∀ u < M / τ + 1, T ≤ τ * u → τ * u < M → τ * u ≠ x → ∀ c < τ / 2, C * cnt (τ * u) T τ c ≤ τ * u

instance (C T M x : ℕ) (L : List ℕ) : Decidable (Chk C T M x L) := by unfold Chk cnt; infer_instance

lemma arith {C T x : ℕ} (hC : C ≤ 48) (hT4 : 4 * C ≤ T) (h3 : Chk C T (8 * C) x L3) (h4 : Chk C T (16 * C) x [420, 660])
    {T' g τ c N : ℕ} (hT : T ≤ T') (hx : g ≠ x) (τ0 : 0 < τ) (h2 : 2 ∣ τ) (τg : τ ∣ g) (hc : c < τ / 2) (hN1 : N ≤ 2 ^ kinds τ)
    (hN2 : N ≤ cnt g T' τ c) (hTg : T' ≤ g) : C * N ≤ g := by
  have hN2 := hN2.trans (cnt_mono (g := g) (τ := τ) (c := c) hT)
  have g0 : 0 < g ∨ C = 0 := by omega
  rcases g0 with g0 | rfl
  swap
  · simp
  have τle := Nat.le_of_dvd g0 τg
  obtain ⟨u, rfl⟩ := τg
  have use : ∀ M L, Chk C T M x L → τ ∈ L → τ * u < M → C * N ≤ τ * u := fun M L h hL hM =>
    (Nat.mul_le_mul_left C hN2).trans (h τ hL u (by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le τ0, mul_comm]; omega) (by omega) hM hx c hc)
  rcases ReflChain.kinds_core τ0 with h5 | ⟨h5, h6⟩ | h5
  · by_cases h6 : 8 * C ≤ τ * u
    · have := Nat.mul_le_mul_left C (hN1.trans (Nat.pow_le_pow_right two_pos h5 : 2 ^ kinds τ ≤ 2 ^ 3))
      omega
    by_cases h7 : kinds τ = 3
    · exact use _ _ h3 (list3 τ (by omega) h2 h7) (by omega)
    · have := Nat.mul_le_mul_left C (hN1.trans (Nat.pow_le_pow_right two_pos (by omega) : 2 ^ kinds τ ≤ 2 ^ 2))
      omega
  · rw [h5] at hN1
    by_cases h7 : 16 * C ≤ τ * u
    · have := Nat.mul_le_mul_left C hN1
      omega
    · exact use _ _ h4 (by rcases ReflFinal.kinds_four τ (by omega) h6 h5 with h | h <;> simp [h]) (by omega)
  · refine le_trans ?_ (h5.trans τle)
    exact Nat.mul_le_mul (by omega) hN1

set_option maxHeartbeats 4000000 in
lemma chk48 : Chk 48 288 384 360 L3 ∧ Chk 48 288 768 360 [420, 660] := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma chk48' : Chk 48 315 384 0 L3 ∧ Chk 48 315 768 0 [420, 660] := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma chk21 : Chk 21 92 168 0 L3 ∧ Chk 21 92 336 0 [420, 660] := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma chk29 : Chk 29 243 232 0 L3 ∧ Chk 29 243 464 0 [420, 660] := by decide +kernel

end ReflShift
