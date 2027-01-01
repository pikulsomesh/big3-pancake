import Mathlib.Tactic

/-! The arithmetic of a big part without the bag of the curve. -/

namespace ReflCellsEven

/-- what a part with `w` points of pairs may lose too much -/
def Ex (m w : ℕ) : ℕ := if w + 8 = 2 * m then 16 else if m = 16 ∧ w = 10 then 4 else 0

/-- small excess -/
def exs (m : ℕ) : ℕ := if m < 16 then 6 else if m < 20 then 4 else 0

lemma ar_zero {m e u R W₀ W₁ T : ℕ} (m18 : 14 ≤ m) (evm : Even m) (hc : 4 ≤ e + e + 2 * u) (hw : e + e + 8 ≤ 2 * m)
    (h5 : 5 ≤ e + e + u) (hu : u < 4) (hW : W₀ + W₁ = e + e)
    (hR : 2 * R + W₀ * W₀ + W₁ * W₁ ≤ (e + e) * (e + e + u) + 2 * (e + e) + T)
    (T1 : T + 2 * u ≤ 2 * u * (e + e + u)) (T2 : T ≤ m * u) (hF : 2 * R + 2 * (e + e) ≤ m * (e + e + u)) :
    2 * R + 4 * m ≤ m * (e + e + 2 * u) + Ex m (e + e) ∨ 2 * R + 4 * m ≤ m * (e + e + 2 * u) + exs m := by
  have sq : 2 * (e * e) ≤ W₀ * W₀ + W₁ * W₁ := by
    zify at hW ⊢; nlinarith [sq_nonneg ((W₀ : ℤ) - W₁), hW, congrArg (fun x : ℤ => x * x) hW]
  interval_cases u
  · by_cases h : e + e + 8 = 2 * m
    · left; rw [Ex, ite_eq_left h]
      obtain rfl : m = e + 4 := by omega
      nlinarith
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + 3 := ⟨e - 3, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ t, m = f + 8 + t := ⟨m - (f + 8), by omega⟩
      right
      rcases Nat.lt_or_ge (f + 8 + t) 16 with h16 | h16
      · rw [exs, ite_eq_left h16]; nlinarith [Nat.zero_le (f * t)]
      · refine le_trans ?_ (Nat.le_add_right _ _); nlinarith [Nat.zero_le (f * t)]
  · right
    by_cases h : 3 * m ≤ 4 * e
    · refine le_trans ?_ (Nat.le_add_right _ _); nlinarith
    by_cases h24 : m < 24
    · obtain ⟨o, rfl⟩ := evm
      have : o = 7 ∨ o = 8 ∨ o = 9 ∨ o = 10 ∨ o = 11 := by omega
      have he : e ≤ 16 := by omega
      have he2 : 2 ≤ e := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> (norm_num [exs]; interval_cases e <;> omega)
    · refine le_trans ?_ (Nat.le_add_right _ _)
      rcases (by omega : e = 2 ∨ 3 ≤ e) with rfl | h3
      · omega
      obtain ⟨f, rfl⟩ : ∃ f, e = f + 3 := ⟨e - 3, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ t, m = 24 + t := ⟨m - 24, by omega⟩
      have : 0 ≤ (f : ℤ) * (3 * (24 + t) - 4 * (f + 3)) := mul_nonneg (by positivity) (by push_cast at *; omega)
      zify at *; nlinarith [mul_nonneg (Int.natCast_nonneg f) (Int.natCast_nonneg t)]
  · right
    refine le_trans ?_ (Nat.le_add_right _ _)
    by_cases h : m ≤ 2 * e
    · nlinarith
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * (f + 2) + 1 + t := ⟨m - (2 * (f + 2) + 1), by omega⟩
    nlinarith [Nat.zero_le (f * t)]
  · right
    refine le_trans ?_ (Nat.le_add_right _ _)
    by_cases h : m ≤ 4 * e
    · nlinarith
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = 4 * (f + 1) + 1 + t := ⟨m - (4 * (f + 1) + 1), by omega⟩
    nlinarith [Nat.zero_le (f * t)]

lemma ar_one {m w u D0 D4 R N S W₀ W₁ T : ℕ} (m18 : 14 ≤ m) (evm : Even m) (evw : Even w) (hc : 4 ≤ w + 2 * u)
    (hw : w + 8 ≤ 2 * m) (hW : W₀ + W₁ = w)
    (h0 : D0 ≤ 2 * R) (hR : 2 * R + W₀ * W₀ + W₁ * W₁ ≤ w * (w + u) + 2 * w + T)
    (T1 : T + 2 * u ≤ 2 * u * (w + u)) (T2 : T ≤ m * u) (hF : 2 * R + S + 2 * w ≤ m * (w + u))
    (hS : (4 * m - 24) * N + D4 ≤ S) (hS8 : w + u ≤ 8 → (6 * m - 40) * N + D4 ≤ S) (h4 : N = 0 → D4 = 0)
    (hz : w + u ≤ 4 → R ≤ 8 ∧ N = 0) (hz4 : w + 2 * u = 4 → R = 0) (hD4 : D4 ≤ 2 * m * N) :
    D0 + D4 + 4 * m ≤ m * (w + 2 * u) + Ex m w ∨ D0 + D4 + 4 * m ≤ m * (w + 2 * u) + exs m := by
  obtain ⟨e, rfl⟩ := evw
  have big : ∀ k, k ≤ N → (4 * m - 24) * k ≤ (4 * m - 24) * N := fun k h => Nat.mul_le_mul_left _ h
  have big8 : ∀ k, k ≤ N → (6 * m - 40) * k ≤ (6 * m - 40) * N := fun k h => Nat.mul_le_mul_left _ h
  have e1 : m * (e + e + 2 * u) = m * (e + e + u) + m * u := by ring
  have pos : 4 * m ≤ m * (e + e + 2 * u) := by
    rw [mul_comm 4]; exact Nat.mul_le_mul_left _ hc
  by_cases hy : e + e + u ≤ 4
  · obtain ⟨r, n⟩ := hz hy
    have := h4 n
    left
    rcases (by omega : e + e + 2 * u = 4 ∨ 6 ≤ e + e + 2 * u) with h | h
    · have := hz4 h; omega
    · have h6 : m * 6 ≤ m * (e + e + 2 * u) := Nat.mul_le_mul_left _ h
      omega
  have hu4 : 4 ≤ u → 4 * m ≤ m * u := fun h => by rw [mul_comm 4]; exact Nat.mul_le_mul_left _ h
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have d4 := h4 hN
    by_cases hu : 4 ≤ u
    · left; have := hu4 hu; omega
    have := ar_zero m18 evm hc hw (by omega) (by omega) hW hR T1 T2 (by omega)
    omega
  · right
    have b1 := big 1 hN
    have b8 := big8 1 hN
    rw [mul_one] at b1 b8
    have u1 : 1 ≤ u → m * 1 ≤ m * u := fun h => Nat.mul_le_mul_left _ h
    have u2 : 2 ≤ u → m * 2 ≤ m * u := fun h => Nat.mul_le_mul_left _ h
    by_cases h24 : 12 ≤ e + e ∨ 2 ≤ u ∨ 1 ≤ u ∧ 4 ≤ e + e
    · rcases h24 with h | h | ⟨h, h'⟩
      · omega
      · have := u2 h; omega
      · have := u1 h; omega
    by_cases h8 : e + e + u ≤ 8
    · have := hS8 h8; omega
    · obtain rfl : e = 5 := by omega
      obtain rfl : u = 0 := by omega
      have sq : 10 * 10 ≤ 2 * (W₀ * W₀ + W₁ * W₁) := by
        zify at hW ⊢; nlinarith [sq_nonneg ((W₀ : ℤ) - W₁)]
      rcases (by omega : N = 1 ∨ 2 ≤ N) with rfl | h
      · unfold exs; split_ifs <;> omega
      · have := big 2 h
        omega

lemma ar_16 {w u D0 D4 R N S W₀ W₁ T : ℕ} (evw : Even w) (hc : 4 ≤ w + 2 * u) (hw : w ≤ 12) (hW : W₀ + W₁ = w)
    (h0 : D0 ≤ 2 * R) (hR : 2 * R + W₀ * W₀ + W₁ * W₁ ≤ w * (w + u) + 2 * w + T)
    (T1 : T + 2 * u ≤ 2 * u * (w + u)) (T2 : T ≤ 16 * u) (hF : 2 * R + S + 2 * w ≤ 16 * (w + u))
    (hS : 40 * N + D4 ≤ S) (hS8 : w + u ≤ 8 → 56 * N + D4 ≤ S) (h4 : N = 0 → D4 = 0)
    (hz : w + u ≤ 4 → R ≤ 8 ∧ N = 0) (hz4 : w + 2 * u = 4 → R = 0) (hD4 : D4 ≤ 32 * N) :
    D0 + D4 + 64 ≤ 16 * (w + 2 * u) + Ex 16 w := by
  obtain ⟨e, rfl⟩ := evw
  have sq : 2 * (e * e) ≤ W₀ * W₀ + W₁ * W₁ := by
    zify at hW ⊢; nlinarith [sq_nonneg ((W₀ : ℤ) - W₁), hW, congrArg (fun x : ℤ => x * x) hW]
  have he : e ≤ 6 := by omega
  by_cases hu : 4 ≤ u
  · rcases Nat.eq_zero_or_pos N with h | h <;> omega
  push Not at hu
  unfold Ex
  interval_cases e <;> interval_cases u <;> norm_num at * <;> omega

theorem ar_main {μ m w u D0 D4 R N S W₀ W₁ T : ℕ} (m18 : 14 ≤ m) (evm : Even m) (evw : Even w) (hc : 4 ≤ w + 2 * u)
    (hw : w + 8 ≤ 2 * m) (hW : W₀ + W₁ = w)
    (h0 : D0 ≤ 2 * R) (hR : 2 * R + W₀ * W₀ + W₁ * W₁ ≤ w * (w + u) + 2 * w + T)
    (T1 : T + 2 * u ≤ 2 * u * (w + u)) (T2 : T ≤ m * u) (hF : 2 * R + S + 2 * w ≤ m * (w + u))
    (hS : (4 * m - 24) * N + D4 ≤ S) (hS8 : w + u ≤ 8 → (6 * m - 40) * N + D4 ≤ S) (h4 : N = 0 → D4 = 0)
    (hz : w + u ≤ 4 → R ≤ 8 ∧ N = 0) (hz4 : w + 2 * u = 4 → R = 0) (hD4 : D4 ≤ 2 * m * N)
    (m4 : 4 ≤ μ)
    (m20 : μ = 4 → w + 4 ≤ m) (hm : μ ∣ m) (hD : μ ∣ D0 + D4) :
    D0 + D4 + 4 * m ≤ m * (w + 2 * u) + Ex m w := by
  rcases ar_one m18 evm evw hc hw hW h0 hR T1 T2 hF hS hS8 h4 hz hz4 hD4 with h | h
  · exact h
  by_cases h16 : m = 16 ∧ μ = 4
  · obtain ⟨rfl, rfl⟩ := h16
    exact ar_16 evw hc (by have := m20 rfl; omega) hW h0 hR T1 T2 hF hS hS8 h4 hz hz4 hD4
  have d1 : μ ∣ D0 + D4 + 4 * m := (Nat.dvd_add_right hD).2 (hm.mul_left 4)
  by_cases h0 : exs m = 0
  · omega
  have m20' : m < 20 := by
    by_contra h; exact h0 (by rw [exs, ite_eq_right (by omega), ite_eq_right (by omega)])
  have key : exs m < μ := by
    obtain ⟨o, rfl⟩ := evm
    obtain ⟨x, hx⟩ := hm
    have hx5 : x ≤ 4 := by
      by_contra h
      have : μ * 5 ≤ μ * x := Nat.mul_le_mul_left _ (by omega)
      omega
    unfold exs
    interval_cases x <;> split_ifs <;> omega
  have sn : ∀ x y : ℕ, μ ∣ x → μ ∣ y → x ≤ y + exs m → x ≤ y := by
    intro x y hx hy h
    by_contra hh
    have h1 := Nat.le_of_dvd (by omega) (Nat.dvd_sub hx hy)
    omega
  exact (sn _ _ d1 (hm.mul_right _) h).trans (Nat.le_add_right _ _)

end ReflCellsEven
