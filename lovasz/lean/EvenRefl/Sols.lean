import ReflDense.Few

/-! The solutions `e` of `(sᵉx)³ = 1`: almost never two consecutive ones; if `1` and `3` are
solutions, so are all `1 + 8k`. -/

namespace EvenRefl

open ReflDense

variable {G : Type*} [Group G] {s x : G}

lemma sol_congr {e e' : ℤ} (h : s ^ e = s ^ e') (h1 : Sol s x e) : Sol s x e' := by
  unfold Sol at *
  rwa [zpow_neg, ← h, ← zpow_neg]

section
variable (hx : x * x = 1) (hr : ∀ z : ℤ, ∀ w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1)
include hx

section
include hr

/-- No two consecutive solutions `e`, `e + 1`, unless `|s|` divides `2e + 1`. -/
lemma no_consec {e : ℤ} (he : ¬ (orderOf s : ℤ) ∣ 2 * e + 1) (h1 : Sol s x e) (h2 : Sol s x (e + 1)) : False := by
  have k := Sol.comm hx (e := -(e + 1)) (e' := -e) (d := 2 * e + 1) (h2.neg hx)
    (by rw [show -(e + 1) + (2 * e + 1) = e by ring]; exact h1) (h1.neg hx)
    (by rw [show -e + (2 * e + 1) = e + 1 by ring]; exact h2)
  rw [show -e - -(e + 1) = 1 by ring, zpow_one] at k
  have k1 : Commute x (s ^ (2 * e + 1)) := by
    rw [← h1.eq hx]
    have c : Commute (s ^ e) (s ^ (2 * e + 1)) := (Commute.refl s).zpow_zpow _ _
    exact (c.mul_left (k.zpow_left e)).mul_left c
  have k2 := hr (2 * e + 1) (2 * e + 1) (by rw [k1.eq, mul_assoc, hx, mul_one])
  exact he (orderOf_dvd_iff_zpow_eq_one.2 k2)

end

/-- If `1` and `3` are solutions, so is `1 + 8k`. -/
lemma sol_eight (h1 : Sol s x 1) (h3 : Sol s x 3) (k : ℤ) : Sol s x (1 + 8 * k) := by
  have n1 := h1.neg hx
  have n3 := h3.neg hx
  have c1 : Commute ((x * s * x) ^ (4 : ℤ)) (s ^ (2 : ℤ)) := by
    have h := Sol.comm hx (e := -3) (e' := 1) (d := 2) n3
      (by rw [show (-3 + 2 : ℤ) = -1 by norm_num]; exact n1) h1
      (by rw [show (1 + 2 : ℤ) = 3 by norm_num]; exact h3)
    rwa [show (1 - -3 : ℤ) = 4 by norm_num] at h
  have c2 : Commute ((x * s * x) ^ (2 : ℤ)) (s ^ (4 : ℤ)) := by
    have h := Sol.comm hx (e := -3) (e' := -1) (d := 4) n3
      (by rw [show (-3 + 4 : ℤ) = 1 by norm_num]; exact h1) n1
      (by rw [show (-1 + 4 : ℤ) = 3 by norm_num]; exact h3)
    rwa [show (-1 - -3 : ℤ) = 2 by norm_num] at h
  have c3 := h1.shift hx (d := 2) (by rw [show (1 + 2 : ℤ) = 3 by norm_num]; exact h3)
  have e1 : x * s ^ (1 : ℤ) * x = s ^ (-1 : ℤ) * x * s ^ (-1 : ℤ) := h1
  unfold Sol
  rw [conj_pow hx]
  set v := x * s * x with hv
  rw [zpow_one] at c3
  rw [zpow_one] at e1
  set A := s ^ (2 : ℤ) with hA
  set B := v ^ (2 : ℤ) with hB
  have hA2 : s ^ (4 : ℤ) = A * A := by rw [hA, ← zpow_add]; rfl
  have hB2 : v ^ (4 : ℤ) = B * B := by rw [hB, ← zpow_add]; rfl
  rw [hB2] at c1
  rw [hA2] at c2
  have hBA : v⁻¹ * A * v = (B * A)⁻¹ := by rw [c3, mul_inv_rev]
  -- `(BA)²` commutes with `B`
  have c4 : Commute (B * A * (B * A)) B := by
    have h5 : v⁻¹ * (A * A) * v = (B * A * (B * A))⁻¹ := by
      calc v⁻¹ * (A * A) * v = (v⁻¹ * A * v) * (v⁻¹ * A * v) := by group
        _ = _ := by rw [hBA, ← mul_inv_rev]
    have h6 : Commute (v⁻¹ * (A * A) * v) B := by
      have h7 : v⁻¹ * B * v = B := by
        rw [hB, mul_assoc, ← zpow_add_one, ← zpow_neg_one, ← zpow_add]; norm_num
      have h8 := c2.eq
      calc v⁻¹ * (A * A) * v * B = v⁻¹ * (A * A) * v * (v⁻¹ * B * v) := by rw [h7]
        _ = v⁻¹ * (A * A * B) * v := by group
        _ = v⁻¹ * (B * (A * A)) * v := by rw [h8]
        _ = (v⁻¹ * B * v) * (v⁻¹ * (A * A) * v) := by group
        _ = _ := by rw [h7]
    rw [h5] at h6
    simpa using h6.inv_left
  have c5 : A * B * (A * B) = B * A * (B * A) := by
    have := c4.eq
    have h5 : B * (A * B * (A * B)) = B * (B * A * (B * A)) := by rw [← this]; simp only [mul_assoc]
    exact mul_left_cancel h5
  have p4 : ∀ y : G, y ^ (4 : ℤ) = y * y * (y * y) := fun y => by
    rw [show (4 : ℤ) = 1 + 1 + (1 + 1) by norm_num, zpow_add, zpow_add, zpow_one]
  have c6 : (B * A) ^ (4 : ℤ) = (A * A) * (A * A) * ((B * B) * (B * B)) := by
    have c2' := c2.eq
    have h6 : ∀ y, B * (A * (A * y)) = A * (A * (B * y)) := fun y => by
      have := congrArg (· * y) c2'
      simp only [mul_assoc] at this; exact this
    have h7 : ∀ y, A * (B * (B * y)) = B * (B * (A * y)) := fun y => by
      have := congrArg (· * y) c1.eq
      simp only [mul_assoc] at this; exact this.symm
    calc (B * A) ^ (4 : ℤ) = B * A * (B * A) * (B * A * (B * A)) := p4 _
      _ = B * A * (B * A) * (A * B * (A * B)) := by rw [c5]
      _ = _ := by
        simp only [mul_assoc]
        rw [h6, ← h7, h6, h6]
  set A4 := A * A * (A * A) with hA4
  set B4 := B * B * (B * B) with hB4
  have a8 : ∀ k : ℤ, s ^ (8 * k) = A4 ^ k := fun k => by
    rw [zpow_mul, hA4, ← hA2, ← zpow_add]; norm_num
  have b8 : ∀ k : ℤ, v ^ (8 * k) = B4 ^ k := fun k => by
    rw [zpow_mul, hB4, ← hB2, ← zpow_add]; norm_num
  have cAB : Commute A4 B4 := by
    have h : Commute (A * A) (B * B) := (c2.mul_left c2).symm
    exact (h.mul_left h).mul_right (h.mul_left h)
  have h8 : v⁻¹ * A4 * v = (A4 * B4)⁻¹ := by
    calc v⁻¹ * A4 * v = (v⁻¹ * A * v) * (v⁻¹ * A * v) * ((v⁻¹ * A * v) * (v⁻¹ * A * v)) := by
          rw [hA4]; group
      _ = ((B * A) ^ (4 : ℤ))⁻¹ := by rw [hBA, p4]; simp only [mul_inv_rev, mul_assoc]
      _ = _ := by rw [c6]
  have h9 : v⁻¹ * A4 ^ (-k) * v = A4 ^ k * B4 ^ k := by
    have h := conj_zpow (i := -k) (a := v⁻¹) (b := A4)
    rw [inv_inv, h8, inv_zpow', neg_neg, cAB.mul_zpow] at h
    exact h.symm
  have e2 : (-(1 + 8 * k) : ℤ) = 8 * (-k) + -1 := by ring
  have e3 : (-(1 + 8 * k) : ℤ) = -1 + 8 * (-k) := by ring
  nth_rw 1 [e2]
  rw [e3, zpow_add v, zpow_add s, zpow_add s (-1), a8, b8, zpow_one]
  calc v * B4 ^ k = v * (A4 ^ k * B4 ^ k * A4 ^ (-k)) := by
        rw [(cAB.zpow_zpow k k).eq, mul_assoc (B4 ^ k), ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    _ = A4 ^ (-k) * v * A4 ^ (-k) := by rw [← h9]; group
    _ = A4 ^ (-k) * (s ^ (-1 : ℤ) * x * s ^ (-1 : ℤ)) * A4 ^ (-k) := by rw [← e1]
    _ = _ := by simp only [mul_assoc]

/-- A solution `L ≥ 2` splits as `j + (L - j)` without solutions, unless `1` and `3` are solutions. -/
lemma exists_free (hr : ∀ z : ℤ, ∀ w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) {L : ℕ}
    (e1 : ¬ (orderOf s : ℤ) ∣ 3) (e2 : ¬ (orderOf s : ℤ) ∣ 2 * L - 1) (e3 : ¬ (orderOf s : ℤ) ∣ 2 * L - 5)
    (hL : 2 ≤ L) (h : Sol s x L) (h13 : ¬ (Sol s x 1 ∧ Sol s x 3)) :
    ∃ j : ℕ, 0 < j ∧ j < L ∧ ¬ Sol s x j ∧ ¬ Sol s x (L - j : ℤ) := by
  by_contra hcon
  push Not at hcon
  have nc1 : ¬ (Sol s x 1 ∧ Sol s x 2) := fun h => no_consec hx hr (e := 1) (by norm_num; exact e1) h.1
    (by norm_num; exact h.2)
  have key : ∀ j : ℕ, 0 < j → j < L → Sol s x j ∨ Sol s x (L - j : ℤ) := fun j h1 h2 => by
    by_cases h3 : Sol s x j
    · exact Or.inl h3
    · exact Or.inr (hcon j h1 h2 h3)
  have k1 : Sol s x 1 := by
    rcases key 1 (by omega) (by omega) with h1 | h1
    · exact_mod_cast h1
    · exact (no_consec hx hr (by push_cast; rwa [show 2 * ((L : ℤ) - 1) + 1 = 2 * L - 1 by ring]) h1
        (by push_cast; rw [sub_add_cancel]; exact h)).elim
  have n2 : ¬ Sol s x 2 := fun h2 => nc1 ⟨k1, h2⟩
  rcases Nat.lt_or_ge L 4 with h4 | h4
  · interval_cases L
    · exact n2 (by exact_mod_cast h)
    · exact h13 ⟨k1, by exact_mod_cast h⟩
  have k2 : Sol s x (L - 2 : ℤ) := by
    rcases key 2 (by omega) (by omega) with h1 | h1
    · exact absurd (by exact_mod_cast h1) n2
    · exact_mod_cast h1
  rcases key 3 (by omega) (by omega) with h1 | h1
  · exact h13 ⟨k1, by exact_mod_cast h1⟩
  · refine no_consec hx hr (by push_cast; rwa [show 2 * ((L : ℤ) - 3) + 1 = 2 * L - 5 by ring]) h1 ?_
    rw [show (L - (3 : ℕ) + 1 : ℤ) = L - 2 by push_cast; ring]; exact k2

end

end EvenRefl
