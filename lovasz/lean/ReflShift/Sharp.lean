import ReflShift.Numbers

/-! The check of the numbers with a list of exceptional periods `g`, each with its own bound for the least pure number. -/

namespace ReflShift

open ReflEv (kinds)
open Finset

def L4 : List ℕ := L3 ++ [390, 396, 408]

/-- The check for `g = τ u < M`, except the `g` in `X`. -/
def ChkB (C T M : ℕ) (X : List (ℕ × ℕ)) (L : List ℕ) : Prop :=
  ∀ τ ∈ L, ∀ u < M / τ + 1, T ≤ τ * u → τ * u < M → τ * u ∉ X.map Prod.fst → C * 2 ^ kinds τ ≤ τ * u ∨ ∀ c < τ / 2, C * cnt (τ * u) T τ c ≤ τ * u

instance (C T M : ℕ) (X : List (ℕ × ℕ)) (L : List ℕ) : Decidable (ChkB C T M X L) := by unfold ChkB cnt kinds; infer_instance

/-- The check of the exceptional periods. -/
def One (C : ℕ) (X : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ X, ∀ τ < p.1 + 1, 2 ∣ τ → τ ∣ p.1 → C * 2 ^ kinds τ ≤ p.1 ∨ ∀ c < τ / 2, C * cnt p.1 p.2 τ c ≤ p.1

instance (C : ℕ) (X : List (ℕ × ℕ)) : Decidable (One C X) := by unfold One cnt kinds; infer_instance

lemma list4 : ∀ τ < 416, 2 ∣ τ → kinds τ = 3 → τ ∈ L4 := by decide +kernel

lemma kinds4 : ∀ τ < 832, 420 ≤ τ → kinds τ = 4 → τ ∈ [420, 660, 780] := by decide +kernel

/-- All checks together. -/
def Good4 (C T : ℕ) (X : List (ℕ × ℕ)) : Prop :=
  C ≤ 52 ∧ ChkB C T (4 * C) X ((List.range (4 * C)).filter fun τ => 0 < τ ∧ 2 ∣ τ) ∧
    ChkB C T (8 * C) X L4 ∧ ChkB C T (16 * C) X [420, 660, 780] ∧ One C X

instance (C T : ℕ) (X : List (ℕ × ℕ)) : Decidable (Good4 C T X) := by unfold Good4; infer_instance

lemma arith4 {C T : ℕ} {X : List (ℕ × ℕ)} (h : Good4 C T X)
    {T' g τ c N : ℕ} (hT : T ≤ T') (hx : ∀ p ∈ X, g = p.1 → p.2 ≤ T') (g0 : 0 < g) (τ0 : 0 < τ) (h2 : 2 ∣ τ) (τg : τ ∣ g)
    (hc : c < τ / 2) (hN1 : N ≤ 2 ^ kinds τ)
    (hN2 : N ≤ cnt g T' τ c) (hTg : T' ≤ g) : C * N ≤ g := by
  obtain ⟨hC, hs, h3, h4, h1⟩ := h
  have τle := Nat.le_of_dvd g0 τg
  by_cases hX : g ∈ X.map Prod.fst
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hX
    rcases h1 p hp τ (Nat.lt_succ_of_le τle) h2 τg with h1 | h1
    · exact (Nat.mul_le_mul_left C hN1).trans h1
    · exact (Nat.mul_le_mul_left C (hN2.trans (cnt_mono (hx p hp rfl)))).trans (h1 c hc)
  have hN2 := hN2.trans (cnt_mono (g := g) (τ := τ) (c := c) hT)
  obtain ⟨u, rfl⟩ := τg
  have use : ∀ M L, ChkB C T M X L → τ ∈ L → τ * u < M → C * N ≤ τ * u := fun M L h hL hM => by
    rcases h τ hL u (by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le τ0, mul_comm]; omega) (by omega) hM hX with h | h
    · exact (Nat.mul_le_mul_left C hN1).trans h
    · exact (Nat.mul_le_mul_left C hN2).trans (h c hc)
  by_cases h40 : τ * u < 4 * C
  · exact use _ _ hs (by rw [List.mem_filter, List.mem_range]; exact ⟨by omega, by simp [τ0, h2]⟩) h40
  rcases ReflChain.kinds_core τ0 with h5 | ⟨h5, h6⟩ | h5
  · by_cases h6 : 8 * C ≤ τ * u
    · have := Nat.mul_le_mul_left C (hN1.trans (Nat.pow_le_pow_right two_pos h5 : 2 ^ kinds τ ≤ 2 ^ 3))
      omega
    by_cases h7 : kinds τ = 3
    · exact use _ _ h3 (list4 τ (by omega) h2 h7) (by omega)
    · have := Nat.mul_le_mul_left C (hN1.trans (Nat.pow_le_pow_right two_pos (by omega) : 2 ^ kinds τ ≤ 2 ^ 2))
      omega
  · rw [h5] at hN1
    by_cases h7 : 16 * C ≤ τ * u
    · have := Nat.mul_le_mul_left C hN1
      omega
    · exact use _ _ h4 (kinds4 τ (by omega) h6 h5) (by omega)
  · refine le_trans ?_ (h5.trans τle)
    exact Nat.mul_le_mul (by omega) hN1

def X52 : List (ℕ × ℕ) := [(300, 269), (336, 281), (360, 321), (396, 303), (408, 267)]
def X48 : List (ℕ × ℕ) := [(300, 261), (336, 275), (360, 315)]
def X21 : List (ℕ × ℕ) := [(80, 69), (120, 89)]

set_option maxHeartbeats 4000000 in
lemma good52 : Good4 52 221 X52 := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma good48 : Good4 48 221 X48 := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma good29 : Good4 29 141 [] := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma good21 : Good4 21 65 X21 := by decide +kernel

end ReflShift
