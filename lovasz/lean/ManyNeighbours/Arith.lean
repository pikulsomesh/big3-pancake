import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! The estimates of `MANY_NEIGHBOURS.md`, section 3, "The inequality", in units of `m` (points)
and `m²` (lines). -/

namespace ManyNeighbours

/-- The inequality `F ≥ K (u + y) / 5`. -/
lemma main_ineq {K u y l : ℚ} (hu : 0 ≤ u) (hy : 0 ≤ y) (hy1 : y ≤ 52 / 100) (hyK : y ≤ K)
    (h2 : 2 ≤ K + u + y) (h2' : K + u + y ≤ 2 + 1 / 100000) (hl : 0 ≤ l) (hl1 : l ≤ 5 / 4 * y) :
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
          rcases le_total K (52 / 100) with h9 | h9
          · nlinarith [mul_nonneg hK (sub_nonneg.2 hyK), mul_nonneg hK (sub_nonneg.2 h9)]
          · rcases le_total K (148 / 100) with h10 | h10
            · have b1 : K * y ≤ K * (52 / 100) := mul_le_mul_of_nonneg_left hy1 hK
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
as in the paper. -/
theorem near_extremal {K a q g ν t ε : ℚ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 1000000000)
    (h1 : K + 2 / 5 * (q - g) + ν ≤ q + t / 100 + ε) (h2 : 2 * q + t ≤ a) (ht : 0 ≤ t)
    (hν : 0 ≤ ν) (hgq : g ≤ q) (hg : 0 ≤ g) (h3 : a - K ≤ 2 + ε) (h4 : a - 2 * K ≤ 515 / 1000)
    (h5 : a ≤ 3 * K + ε) (hK : 1 / 120 ≤ K) (h6 : 4 * g + 2 * q - 2 * ν - a ≤ g * a + ε) :
    a ≤ 4 + 10 * ε ∧ 2 - 100000 * ε ≤ g ∧ ν ≤ 100000 * ε := by
  -- shifted variables
  set l := q - g with hl
  set D := a - 2 * q with hD
  have hl0 : 0 ≤ l := by linarith
  have hDt : t ≤ D := by linarith
  have d1 : 98 / 100 * D ≤ (a - 2 * K) - 4 / 5 * l - 2 * ν + 2 * ε := by linarith
  set y := a - 2 * K + 2 * ε with hy
  set K₁ := K + 3 * ε with hK₁
  set u := 2 - (a - K) + ε with hu
  have y0 : 4 / 5 * l ≤ y := by linarith
  have a1 := main_ineq (K := K₁) (u := u) (y := y) (l := l) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) hl0 (by linarith)
  have g3 : g ≤ 3 := by linarith
  have e1 : 2 * u + y = 4 - a + 4 * ε := by simp only [hu, hy]; ring
  have p0 : 0 ≤ 2 * u + y := by linarith
  have p5 : 2 * u + y ≤ 5 := by linarith
  have e2 : K₁ - 3 / 5 * l - 103 / 10000 * (y - 4 / 5 * l) ≤ g + 5 * ε := by
    simp only [hK₁]; linarith
  have e3 := mul_le_mul_of_nonneg_left e2 p0
  have e4 : (2 * u + y) * (g + 5 * ε) ≤ (4 - a) * g + 37 * ε := by
    rw [e1]
    have : ε * g ≤ ε * 3 := mul_le_mul_of_nonneg_left g3 hε
    have h7 : (4 - a + 4 * ε) * ε ≤ 5 * ε := mul_le_mul_of_nonneg_right (by linarith) hε
    nlinarith
  have e5 : (4 - a) * g ≤ 2 * ν + D + ε := by simp only [hD]; linarith
  have e6 : 2 * ν + D ≤ 10205 / 10000 * (y - 4 / 5 * l) := by linarith
  have e7 : 1 / 5 * (K₁ * (u + y)) ≤ 38 * ε := by linarith
  have uy : 0 ≤ u + y := by linarith
  have e8 : u + y ≤ 22800 * ε := by
    have : 1 / 120 * (u + y) ≤ K₁ * (u + y) := mul_le_mul_of_nonneg_right (by linarith) uy
    linarith
  have hu0 : 0 ≤ u := by linarith
  have hy0 : 0 ≤ y := by linarith
  refine ⟨by linarith, ?_, by linarith⟩
  have : D ≤ 2 * y := by linarith
  linarith

/-- The integers of the account, brought to units. -/
theorem units {m ka hh qa ta la na A g : ℚ} (hμ : 1000000000000000000 ≤ m) (p1 : 0 ≤ ka)
    (p2 : 0 ≤ qa) (p3 : 0 ≤ ta) (p4 : 0 ≤ na) (p5 : 0 ≤ A) (p6 : 0 ≤ g)
    (c1 : 120 * ka ≥ m) (c2 : hh * m ≤ 120 * ka) (c3 : 2 * qa + ta ≤ m * A)
    (c4 : A ≤ ka + (2 * m + 4)) (c5 : 1000 * A ≤ 2000 * ka + 514 * m) (c6 : A ≤ 3 * ka + 4)
    (c7 : qa ≤ g + la) (c8 : g ≤ qa)
    (acc : ka - 2 * hh - (1 + 100 / m) * (qa / m) - ta / m / 100 + 2 / 5 * (la / m) + na / m ≤ 0)
    (h6 : 2 * g * (m - 50) - 2 * m * na + 2 * m * g + 2 * m * qa - m * m * A ≤ g * (A + 2)) :
    A ≤ 4 * m + m / 1000000 ∧ 2 * m * m - m * m / 1000000 ≤ g ∧ 2000 * na ≤ m * m / 1000000 := by
  have hM : (0 : ℚ) < m := lt_of_lt_of_le (by norm_num) hμ
  have m0 : m ≠ 0 := hM.ne'
  set k : ℚ := ka / m with hk
  set a : ℚ := A / m with ha
  set q : ℚ := qa / m / m with hq
  set γ : ℚ := g / m / m with hγ
  set ν : ℚ := na / m / m with hν
  set t : ℚ := ta / m / m with ht
  set ε : ℚ := 1100 / m with hε
  have ek : ka = k * m := by rw [hk]; field_simp
  have ea : A = a * m := by rw [ha]; field_simp
  have eq : qa = q * m * m := by rw [hq]; field_simp
  have eg : g = γ * m * m := by rw [hγ]; field_simp
  have en : na = ν * m * m := by rw [hν]; field_simp
  have et : ta = t * m * m := by rw [ht]; field_simp
  have eε : ε * m = 1100 := by rw [hε]; field_simp
  have k0 : 0 ≤ k := by positivity
  have a0 : 0 ≤ a := by positivity
  have q0 : 0 ≤ q := by positivity
  have γ0 : 0 ≤ γ := by positivity
  have ν0 : 0 ≤ ν := by positivity
  have t0 : 0 ≤ t := by positivity
  have ε0 : 0 ≤ ε := by positivity
  have ε1 : ε ≤ 1 / 500000000000000 := by
    rw [hε, div_le_div_iff₀ hM (by norm_num)]; linarith
  have d1 : 1 / 120 ≤ k := by rw [hk, le_div_iff₀ hM]; linarith
  have dH : hh ≤ 120 * k := by rw [hk, ← mul_div_assoc, le_div_iff₀ hM]; exact c2
  have d3 : 2 * q + t ≤ a := by
    have h8 : (2 * q + t) * (m * m) ≤ a * (m * m) := by
      rw [eq, et, ea] at c3; linarith
    exact le_of_mul_le_mul_right h8 (by positivity)
  have s4 : (4 : ℚ) = 4 / 1100 * ε * m := by rw [mul_assoc, eε]; norm_num
  have d4 : a ≤ k + 2 + 4 / 1100 * ε := by
    have h8 : a * m ≤ (k + 2 + 4 / 1100 * ε) * m := by
      rw [ek, ea] at c4; linarith
    exact le_of_mul_le_mul_right h8 hM
  have d5 : a ≤ 2 * k + 514 / 1000 := by
    have h8 : a * m ≤ (2 * k + 514 / 1000) * m := by rw [ek, ea] at c5; linarith
    exact le_of_mul_le_mul_right h8 hM
  have d6 : a ≤ 3 * k + 4 / 1100 * ε := by
    have h8 : a * m ≤ (3 * k + 4 / 1100 * ε) * m := by rw [ek, ea] at c6; linarith
    exact le_of_mul_le_mul_right h8 hM
  have d8 : γ ≤ q := by
    have h8 : γ * (m * m) ≤ q * (m * m) := by rw [eg, eq] at c8; linarith
    exact le_of_mul_le_mul_right h8 (by positivity)
  -- the account in units
  have acc1 : k - 2 / 5 * γ + 2 / 5 * q + ν ≤ q + t / 100 + (240 * k + 100 * q) / 1100 * ε := by
    have h8 : 2 / 5 * (qa / m - g / m) ≤ 2 / 5 * (la / m) := by
      rw [← sub_div]
      have : (qa - g) / m ≤ la / m := by gcongr; linarith
      linarith
    have h1 := acc
    have r1 : qa / m = q * m := by rw [eq]; field_simp
    have r2 : g / m = γ * m := by rw [eg]; field_simp
    have r3 : na / m = ν * m := by rw [en]; field_simp
    have r4 : ta / m = t * m := by rw [et]; field_simp
    have r5 : (100 / m : ℚ) * (q * m) = 100 * q := by field_simp
    rw [r1, r2] at h8
    rw [r1, r3, r4, ek] at h1
    have h10 : (k - 2 / 5 * γ + 2 / 5 * q + ν) * m ≤
        (q + t / 100 + (240 * k + 100 * q) / 1100 * ε) * m := by
      have r6 : (240 * k + 100 * q) / 1100 * ε * m = 240 * k + 100 * q := by
        rw [mul_assoc, eε]; ring
      linarith
    exact le_of_mul_le_mul_right h10 hM
  have k3 : k ≤ 3 := by
    have : (240 * k + 100 * q) / 1100 * ε ≤ (240 * k + 100 * q) / 1100 * (1 / 1000) := by
      gcongr; linarith
    linarith
  have h1' : k + 2 / 5 * (q - γ) + ν ≤ q + t / 100 + ε := by
    have : (240 * k + 100 * q) / 1100 * ε ≤ 1 * ε := by gcongr; linarith
    linarith
  have h6' : 4 * γ + 2 * q - 2 * ν - a ≤ γ * a + ε := by
    have h8 : (4 * γ + 2 * q - 2 * ν - a) * (m * m * m) ≤ (γ * a + 102 / 1100 * γ * ε) * (m * m * m) := by
      rw [eg, en, eq, ea] at h6
      have r1 : 102 / 1100 * γ * ε * (m * m * m) = 102 * (γ * m * m) := by
        rw [show 102 / 1100 * γ * ε * (m * m * m : ℚ) = 102 / 1100 * γ * (ε * m) * (m * m) by ring,
          eε]; ring
      rw [add_mul, r1]
      linarith
    have h9 := le_of_mul_le_mul_right h8 (by positivity)
    have : 102 / 1100 * γ * ε ≤ 1 * ε := by gcongr; linarith
    linarith
  obtain ⟨f1, f2, f3⟩ := near_extremal ε0 (by linarith) h1' d3 t0 ν0 d8 γ0
    (by linarith) (by linarith) (by linarith) d1 h6'
  have mm : (0 : ℚ) < m * m := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [ea]
    have : a * m ≤ (4 + 1 / 1000000) * m := by gcongr; linarith
    linarith
  · rw [eg]
    have : (2 - 1 / 1000000) * (m * m : ℚ) ≤ γ * (m * m) := by gcongr; linarith
    linarith
  · rw [en]
    have h10 : ν ≤ 1 / 2000000000 := by linarith
    have : ν * (m * m) ≤ 1 / 2000000000 * (m * m : ℚ) := by gcongr
    linarith

end ManyNeighbours
