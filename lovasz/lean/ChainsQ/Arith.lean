import ManyNeighbours.Arith

/-! The estimates of `CHAINS.md`, section 2, "First pass" and "Second pass", in units of `m` (points)
and `m²` (lines); `h` stands for `1/m`. -/

namespace ChainsQ

/-- `ManyNeighbours.main_ineq` for `y` up to `0.69`. -/
lemma main_ineq {K u y l : ℚ} (hu : 0 ≤ u) (hy : 0 ≤ y) (hy1 : y ≤ 69 / 100) (hyK : y ≤ K)
    (h2 : 2 ≤ K + u + y) (h2' : K + u + y ≤ 2 + 1 / 1000) (hl : 0 ≤ l) (hl1 : l ≤ 5 / 4 * y) :
    1 / 5 * (K * (u + y)) ≤
      (2 * u + y) * (K - 3 / 5 * l - 103 / 10000 * (y - 4 / 5 * l)) -
        10205 / 10000 * (y - 4 / 5 * l) := by
  have hK : 0 ≤ K := hy.trans hyK
  by_cases hs : 0 ≤ 8164 / 10000 - (2 * u + y) * (59176 / 100000)
  · -- the worst case is `l = 0`
    have h3 : 0 ≤ l * (8164 / 10000 - (2 * u + y) * (59176 / 100000)) := mul_nonneg hl hs
    have h4 : 1 / 5 * (K * (u + y)) ≤ (2 * u + y) * (K - 103 / 10000 * y) - 10205 / 10000 * y := by
      rcases le_total 2 (K + y) with hKy | hKy
      · have a1 : 0 ≤ u * (9 / 5 * K - 206 / 10000 * y) := mul_nonneg hu (by linarith)
        have a2 : 0 ≤ y * (4 / 5 * K - 103 / 10000 * y - 10205 / 10000) :=
          mul_nonneg hy (by linarith)
        nlinarith
      -- `u` as small as possible
      have h5 : 0 ≤ (u - (2 - K - y)) * (2 * (K - 103 / 10000 * y) - 1 / 5 * K) :=
        mul_nonneg (by linarith) (by linarith)
      have h6 : 1 / 5 * (K * (2 - K)) ≤
          (4 - 2 * K - y) * (K - 103 / 10000 * y) - 10205 / 10000 * y := by
        have hp : 0 ≤ 4 - 2 * K - y := by linarith
        have h7 : (4 - 2 * K - y) * (9897 / 10000 * K) ≤
            (4 - 2 * K - y) * (K - 103 / 10000 * y) := by
          apply mul_le_mul_of_nonneg_left _ hp; linarith
        have h8 : 1 / 5 * (K * (2 - K)) ≤
            (4 - 2 * K - y) * (9897 / 10000 * K) - 10205 / 10000 * y := by
          rcases le_total K (69 / 100) with h9 | h9
          · nlinarith [mul_nonneg hK (sub_nonneg.2 hyK), mul_nonneg hK (sub_nonneg.2 h9)]
          · rcases le_total K (131 / 100) with h10 | h10
            · have b1 : K * y ≤ K * (69 / 100) := mul_le_mul_of_nonneg_left hy1 hK
              have b2 := mul_nonneg (sub_nonneg.2 h9) (sub_nonneg.2 h10)
              nlinarith
            · have b1 : K * y ≤ K * (2 - K) := mul_le_mul_of_nonneg_left (by linarith) hK
              have b2 : 0 ≤ (2 - K) * (7897 / 10000 * K - 10205 / 10000) :=
                mul_nonneg (by linarith) (by linarith)
              nlinarith
        linarith
      nlinarith
    nlinarith
  · push Not at hs
    have h3 : 0 ≤ (5 / 4 * y - l) * ((2 * u + y) * (59176 / 100000) - 8164 / 10000) :=
      mul_nonneg (by linarith) (by linarith)
    have h4 : 1 / 5 * (K * (u + y)) ≤ (2 * u + y) * (K - 3 / 4 * y) := by
      have h5 : (2 * u + y) * (1 / 4 * K) ≤ (2 * u + y) * (K - 3 / 4 * y) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
      nlinarith [mul_nonneg hK hu, mul_nonneg hK hy]
    nlinarith

/-- **The numbers of the huge parts are almost those of the extremal structure.** `K`: bags, `a`:
points, `q`: lines with two bags in one huge part, `g`: those with a good outer point, `ν`, `t`:
as in `ManyNeighbours.near_extremal`. All errors are multiples of `h`. -/
theorem near_extremal {K a q g ν t h : ℚ} (h0 : 0 ≤ h) (hh : h ≤ 1 / 2000000)
    (h1 : K + 2 / 5 * (q - g) + ν ≤ q + t / 100 + (82 * K + 100 * q) * h) (h2 : 2 * q + t ≤ a)
    (ht : 0 ≤ t) (hν : 0 ≤ ν) (hgq : g ≤ q) (hg : 0 ≤ g) (h3 : a ≤ K + 2 + 4 * h)
    (h4 : a ≤ 2 * K + 688 / 1000) (h5 : a ≤ 3 * K + 4 * h) (hK : 1 / 41 ≤ K)
    (h6 : 4 * g + 2 * q - 2 * ν - a ≤ g * a + 102 * g * h) :
    a ≤ 4 + 750 * h ∧ 2 - 2300 * h ≤ g ∧ a - 2 * g ≤ 2600 * h ∧ ν ≤ 920 * h := by
  have K0 : 0 ≤ K := by linarith
  have Kh : K * h ≤ K * (1 / 2000000) := mul_le_mul_of_nonneg_left hh K0
  have qh : q * h ≤ (K / 2 + 1 + 2 * h) * h := mul_le_mul_of_nonneg_right (by linarith) h0
  have hh2 : h * h ≤ 1 / 2000000 * h := mul_le_mul_of_nonneg_right hh h0
  have K2 : K ≤ 2001 / 1000 := by nlinarith
  have Kh' : K * h ≤ 2001 / 1000 * h := mul_le_mul_of_nonneg_right K2 h0
  obtain ⟨e, he⟩ : ∃ e, e = (82 * K + 100 * q) * h := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; exact mul_nonneg (by linarith) h0
  have eh : e ≤ 366 * h := by rw [he]; nlinarith
  rw [← he] at h1
  -- shifted variables
  set l := q - g with hl
  set D := a - 2 * q with hD
  have hl0 : 0 ≤ l := by linarith
  have hDt : t ≤ D := by linarith
  have d1 : 98 / 100 * D ≤ (a - 2 * K) - 4 / 5 * l - 2 * ν + 2 * e := by linarith
  set y := a - 2 * K + 2 * e with hy
  set K₁ := K + 4 * h + 2 * e with hK₁
  set u := 2 - (a - K) + 4 * h with hu
  have y0 : 4 / 5 * l ≤ y := by linarith
  have a1 := main_ineq (K := K₁) (u := u) (y := y) (l := l) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) hl0 (by linarith)
  have g3 : g ≤ 201 / 100 := by linarith
  have e1 : 2 * u + y = 4 - a + 8 * h + 2 * e := by simp only [hu, hy]; ring
  have p0 : 0 ≤ 2 * u + y := by linarith
  have p5 : 2 * u + y ≤ 401 / 100 := by linarith
  have e2 : K₁ - 3 / 5 * l - 103 / 10000 * (y - 4 / 5 * l) ≤ g + 1102 * h := by
    simp only [hK₁]; linarith
  have e3 := mul_le_mul_of_nonneg_left e2 p0
  have e5 : (4 - a) * g ≤ 2 * ν + D + 102 * (g * h) := by simp only [hD]; linarith
  have e6 : 2 * ν + D ≤ 10205 / 10000 * (y - 4 / 5 * l) := by linarith
  have gh : g * h ≤ 201 / 100 * h := mul_le_mul_of_nonneg_right g3 h0
  have ge : g * (8 * h + 2 * e) ≤ g * (740 * h) := mul_le_mul_of_nonneg_left (by linarith) hg
  have e4 : (2 * u + y) * (g + 1102 * h) ≤
      2 * ν + D + 1693 * h + 1102 * ((2 * u + y) * h) := by
    have : (2 * u + y) * (g + 1102 * h) =
        (4 - a) * g + g * (8 * h + 2 * e) + 1102 * ((2 * u + y) * h) := by rw [e1]; ring
    rw [this]; linarith
  -- the first pass
  have p6 : (2 * u + y) * h ≤ 401 / 100 * h := mul_le_mul_of_nonneg_right p5 h0
  have e7 : K₁ * (u + y) ≤ 30600 * h := by linarith
  have uy : 0 ≤ u + y := by linarith
  have e8 : u + y ≤ 63 / 100 := by
    have : 1 / 41 * (u + y) ≤ K₁ * (u + y) := mul_le_mul_of_nonneg_right (by linarith) uy
    linarith
  have e9 : u + y ≤ 12 / 1000 := by
    have : 137 / 100 * (u + y) ≤ K₁ * (u + y) := mul_le_mul_of_nonneg_right (by linarith) uy
    linarith
  -- the second pass
  have hu0 : 0 ≤ u := by linarith
  have hy0 : 0 ≤ y := by linarith
  have p7 : (2 * u + y) * h ≤ 24 / 1000 * h := mul_le_mul_of_nonneg_right (by linarith) h0
  have f1 : (2 * u + y) * (197 / 100) ≤
      (2 * u + y) * (K₁ - 3 / 5 * l - 103 / 10000 * (y - 4 / 5 * l)) :=
    mul_le_mul_of_nonneg_left (by linarith) p0
  have f2 : 197 / 100 * (2 * u + y) - 10205 / 10000 * (y - 4 / 5 * l) ≤ 1720 * h := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The integers of the account, brought to units. -/
theorem units {m ka hh qa ta la na A g : ℚ} (hμ : 2000000 ≤ m) (p1 : 0 ≤ ka)
    (p2 : 0 ≤ qa) (p3 : 0 ≤ ta) (p4 : 0 ≤ na) (p6 : 0 ≤ g)
    (c1 : 41 * ka ≥ m) (c2 : hh * m ≤ 41 * ka) (c3 : 2 * qa + ta ≤ m * A)
    (c4 : A ≤ ka + (2 * m + 4)) (c5 : 1000 * A ≤ 2000 * ka + 688 * m) (c6 : A ≤ 3 * ka + 4)
    (c7 : qa ≤ g + la) (c8 : g ≤ qa)
    (acc : ka - 2 * hh - (1 + 100 / m) * (qa / m) - ta / m / 100 + 2 / 5 * (la / m) + na / m ≤ 0)
    (h6 : 2 * g * (m - 50) - 2 * m * na + 2 * m * g + 2 * m * qa - m * m * A ≤ g * (A + 2)) :
    A ≤ 40004 / 10000 * m ∧ 19988 / 10000 * (m * m) ≤ g ∧ m * A - 2 * g ≤ 13 / 10000 * (m * m) ∧
      252 * na ≤ 117 / 1000 * (m * m) := by
  have hM : (0 : ℚ) < m := lt_of_lt_of_le (by norm_num) hμ
  have m0 : m ≠ 0 := hM.ne'
  obtain ⟨k, ek⟩ : ∃ k, ka = k * m := ⟨ka / m, by field_simp⟩
  obtain ⟨a, ea⟩ : ∃ a, A = a * m := ⟨A / m, by field_simp⟩
  obtain ⟨q, eq⟩ : ∃ q, qa = q * m * m := ⟨qa / m / m, by field_simp⟩
  obtain ⟨γ, eg⟩ : ∃ γ, g = γ * m * m := ⟨g / m / m, by field_simp⟩
  obtain ⟨ν, en⟩ : ∃ ν, na = ν * m * m := ⟨na / m / m, by field_simp⟩
  obtain ⟨t, et⟩ : ∃ t, ta = t * m * m := ⟨ta / m / m, by field_simp⟩
  obtain ⟨h, eh⟩ : ∃ h, h = 1 / m := ⟨_, rfl⟩
  have hm1 : h * m = 1 := by rw [eh]; field_simp
  have h0 : 0 ≤ h := by rw [eh]; positivity
  have hh1 : h ≤ 1 / 2000000 := by rw [eh, div_le_div_iff₀ hM (by norm_num)]; linarith
  have M2 : 0 < m * m := by positivity
  have pos : ∀ x : ℚ, 0 ≤ x * m * m → 0 ≤ x := fun x hx => by
    rw [mul_assoc] at hx; exact nonneg_of_mul_nonneg_left hx M2
  subst ek ea eq eg en et
  have d1 : 1 / 41 ≤ k := le_of_mul_le_mul_right (by linarith) hM
  have dH : hh ≤ 41 * k := le_of_mul_le_mul_right (by linarith) hM
  have d3 : 2 * q + t ≤ a := le_of_mul_le_mul_right (by linarith) M2
  have d4 : a ≤ k + 2 + 4 * h := le_of_mul_le_mul_right (by linarith) hM
  have d5 : a ≤ 2 * k + 688 / 1000 := le_of_mul_le_mul_right (by linarith) hM
  have d6 : a ≤ 3 * k + 4 * h := le_of_mul_le_mul_right (by linarith) hM
  have d8 : γ ≤ q := le_of_mul_le_mul_right (by linarith) M2
  -- the account in units
  have acc1 : k + 2 / 5 * (q - γ) + ν ≤ q + t / 100 + (82 * k + 100 * q) * h := by
    have h8 : (q - γ) * m ≤ la / m := by rw [le_div_iff₀ hM]; linarith
    have r1 : q * m * m / m = q * m := by field_simp
    have r3 : ν * m * m / m = ν * m := by field_simp
    have r4 : t * m * m / m = t * m := by field_simp
    have r5 : (100 / m : ℚ) * (q * m) = 100 * q := by field_simp
    rw [r1, r3, r4, add_mul, r5] at acc
    refine le_of_mul_le_mul_right (a := m) ?_ hM
    have r6 : (82 * k + 100 * q) * h * m = 82 * k + 100 * q := by rw [mul_assoc, hm1, mul_one]
    linarith
  have h6' : 4 * γ + 2 * q - 2 * ν - a ≤ γ * a + 102 * γ * h := by
    refine le_of_mul_le_mul_right (a := m * m * m) ?_ (by positivity)
    have r1 : 102 * γ * h * (m * m * m) = 102 * (γ * m * m) := by
      rw [show 102 * γ * h * (m * m * m : ℚ) = 102 * γ * (h * m) * (m * m) by ring, hm1]; ring
    rw [add_mul, r1]
    linarith
  obtain ⟨f1, f2, f3, f4⟩ := near_extremal h0 hh1 acc1 d3 (pos _ p3) (pos _ p4) d8 (pos _ p6) d4 d5
    d6 d1 h6'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hM.le
  · have : 19988 / 10000 * (m * m) ≤ γ * (m * m) :=
      mul_le_mul_of_nonneg_right (by linarith) M2.le
    linarith
  · have : (a - 2 * γ) * (m * m) ≤ 13 / 10000 * (m * m) :=
      mul_le_mul_of_nonneg_right (by linarith) M2.le
    linarith
  · have : 252 * ν * (m * m) ≤ 117 / 1000 * (m * m) :=
      mul_le_mul_of_nonneg_right (by linarith) M2.le
    linarith

end ChainsQ
