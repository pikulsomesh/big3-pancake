import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Int.Basic

/-! Three positions whose order multiplication by `k` reverses. `m = |bc|`, `z (bc) z = (bc) ^ k`, and `e` is
the least positive exponent for which `a (bc) ^ e a` lies in the block. -/

namespace PairLine

/-- `x` and `y` are the positions of one octagon on the two lines of a block. -/
def Pos (m k : ℕ) (e x y : ℕ) : Prop := 0 < x ∧ x < m ∧ 0 < y ∧ y < m ∧ k * x % m = y ∧ ¬ e ∣ x

/-- Three octagons that occur in opposite orders on the two lines. -/
def Rev3 (m k e : ℕ) : Prop := ∃ x₁ x₂ x₃ y₁ y₂ y₃ : ℕ, Pos m k e x₁ y₁ ∧ Pos m k e x₂ y₂ ∧ Pos m k e x₃ y₃ ∧
  x₁ < x₂ ∧ x₂ < x₃ ∧ y₃ < y₂ ∧ y₂ < y₁

lemma mod_of {m k x y : ℕ} (hy : y < m) (h : (m : ℤ) ∣ k * x - y) : k * x % m = y := by
  have h1 : ((k * x : ℕ) : ℤ) ≡ (y : ℕ) [ZMOD m] := (Int.modEq_iff_dvd.2 (by push_cast; rw [← dvd_neg]; simpa using h))
  have := Int.natCast_modEq_iff.1 h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hy] at this
  exact this

/-- Positions with a given sum: `(k + 1) x ≡ s`. -/
lemma pos_sum {m k e x s : ℕ} (h0 : 0 < x) (h1 : x < m) (h2 : x < s) (h3 : s < m + x)
    (h : (m : ℤ) ∣ (k + 1) * x - s) (he : ¬ e ∣ x) : Pos m k e x (s - x) :=
  ⟨h0, h1, by omega, by omega, mod_of (by omega) (by
    rw [Nat.cast_sub h2.le]; convert h using 1; ring), he⟩

theorem rev3 {m k e : ℕ} (h4 : 4 ∣ m) (hm : 0 < m) (hk : k * k % m = 1 % m) (hkm : k < m) (k1 : k ≠ 1)
    (h2 : ¬ m ∣ 2 * (k + 1)) (he : e ∣ m) (e3 : 3 ≤ e) : Rev3 m k e := by
  have hkz : (m : ℤ) ∣ k * k - 1 := by
    have : (1 : ℕ) ≡ k * k [MOD m] := hk.symm
    have := (Nat.modEq_iff_dvd.1 this)
    simpa using this
  have hm2 : 2 ∣ m := Dvd.dvd.trans (by norm_num) h4
  have kodd : k % 2 = 1 := by
    have h1 : (2 : ℤ) ∣ k * k - 1 := (Int.natCast_dvd_natCast.2 hm2).trans hkz
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · obtain ⟨l, rfl⟩ := Nat.dvd_of_mod_eq_zero h
      push_cast at h1
      obtain ⟨r, hr⟩ := h1
      have : (2 : ℤ) * (2 * l * l - r) = 1 := by linarith
      omega
    · exact h
  -- the case `k = 1 + m / 2`
  by_cases half : 2 * k = m + 2
  · obtain ⟨n, rfl⟩ := h4
    have hkn : k = 2 * n + 1 := by omega
    have n0 : 0 < n := by omega
    have n1 : n ≠ 1 := by
      rintro rfl
      exact h2 ⟨2, by omega⟩
    have e2 : ¬ e ∣ 2 := fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    refine ⟨1, 2, 2 * n + 1, 2 * n + 1, 2, 1, ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩,
      ⟨by omega, by omega, by omega, by omega, ?_, e2⟩, ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩,
      by omega, by omega, by omega, by omega⟩
    · rw [hkn, mul_one, Nat.mod_eq_of_lt (by omega)]
    · exact fun h => e2 (h.trans (one_dvd _))
    · rw [hkn, show (2 * n + 1) * 2 = 2 + 4 * n by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [hkn] at hk; rw [hkn, hk, Nat.mod_eq_of_lt (by omega)]
    · intro h
      apply e2
      have h5 : e ∣ 2 * (2 * n + 1) := h.mul_left 2
      rw [show 2 * (2 * n + 1) = 4 * n + 2 by ring] at h5
      exact (Nat.dvd_add_right he).1 h5
  -- `g = gcd (k + 1, m)` and `m = g h`
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd (k + 1) m := ⟨_, rfl⟩
  have g0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right _ hm
  obtain ⟨h, hh⟩ : g ∣ m := hg ▸ Nat.gcd_dvd_right _ _
  obtain ⟨l, hl⟩ : g ∣ k + 1 := hg ▸ Nat.gcd_dvd_left _ _
  have cop : Nat.Coprime l h := by
    have : Nat.gcd (g * l) (g * h) = g := by rw [← hl, ← hh, ← hg]
    rw [Nat.gcd_mul_left] at this
    exact Nat.eq_of_mul_eq_mul_left g0 (by rw [this, mul_one])
  have h0 : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have h3 : 3 ≤ h := by
    by_contra h'
    apply h2
    have : h = 1 ∨ h = 2 := by omega
    rcases this with rfl | rfl
    · exact ⟨2 * l, by rw [hl, hh]; ring⟩
    · exact ⟨l, by rw [hl, hh]; ring⟩
  have g2 : 2 ∣ g := hg ▸ Nat.dvd_gcd (by omega) hm2
  have g4 : 4 ≤ g := by
    by_contra h'
    have g2' : g = 2 := by omega
    -- `m / 2` divides `k - 1`
    have hh2 : (h : ℤ) ∣ k - 1 := by
      have e1 : ((k : ℤ) * k - 1) = 2 * (l * (k - 1)) := by
        have : (k : ℤ) + 1 = 2 * l := by rw [g2'] at hl; exact_mod_cast hl
        linear_combination (k - 1 : ℤ) * this
      rw [e1, hh, g2'] at hkz
      push_cast at hkz
      have := Int.dvd_of_mul_dvd_mul_left (by norm_num : (2 : ℤ) ≠ 0) hkz
      exact (Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using cop.symm)).dvd_of_dvd_mul_left this
    obtain ⟨r, hr⟩ := hh2
    have hm' : m = 2 * h := by rw [hh, g2']
    have r0 : 0 < r := by
      by_contra hc
      have : (h : ℤ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have k0 : k ≠ 0 := by omega
      omega
    have r1 : r < 2 := by
      by_contra hc
      have : (h : ℤ) * 2 ≤ h * r := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have : r = 1 := by omega
    subst this
    omega
  have hgz : (m : ℤ) = g * h := by exact_mod_cast hh
  have hlz : (k : ℤ) + 1 = g * l := by exact_mod_cast hl
  have gh3 : g * h = m := hh.symm
  -- multiples of `h`
  have mul : ∀ i : ℕ, 0 < i → i < g → ¬ e ∣ i * h → Pos m k e (i * h) (m - i * h) := by
    intro i i0 i1 he'
    have : i * h < g * h := Nat.mul_lt_mul_of_pos_right i1 h0
    exact pos_sum (Nat.mul_pos i0 h0) (by omega) (by omega) (by have := Nat.mul_pos i0 h0; omega)
      ⟨l * i - 1, by rw [hlz, hgz]; push_cast; ring⟩ he'
  by_cases ce : Nat.Coprime e h
  · have e1 : ¬ e ∣ 1 * h := fun h' => by
      have := Nat.le_of_dvd (by norm_num) (ce.dvd_of_dvd_mul_right h'); omega
    have e2 : ¬ e ∣ 2 * h := fun h' => by
      have := Nat.le_of_dvd (by norm_num) (ce.dvd_of_dvd_mul_right h'); omega
    have l3 : 3 * h < g * h := Nat.mul_lt_mul_of_pos_right (by omega) h0
    by_cases e3' : e = 3
    · have g5 : g ≠ 4 := by
        rintro rfl
        rw [hh, e3'] at he
        rw [e3'] at ce
        have : 3 ∣ 4 := ce.dvd_of_dvd_mul_right he
        omega
      have l4 : 4 * h < g * h := Nat.mul_lt_mul_of_pos_right (by omega) h0
      have e4 : ¬ e ∣ 4 * h := fun h' => by
        have := ce.dvd_of_dvd_mul_right h'
        rw [e3'] at this; omega
      exact ⟨_, _, _, _, _, _, mul 1 (by omega) (by omega) e1, mul 2 (by omega) (by omega) e2,
        mul 4 (by omega) (by omega) e4, by omega, by omega, by omega, by omega⟩
    · have e4 : ¬ e ∣ 3 * h := fun h' => by
        have := Nat.le_of_dvd (by norm_num) (ce.dvd_of_dvd_mul_right h'); omega
      exact ⟨_, _, _, _, _, _, mul 1 (by omega) (by omega) e1, mul 2 (by omega) (by omega) e2,
        mul 3 (by omega) (by omega) e4, by omega, by omega, by omega, by omega⟩
  -- a common factor of `e` and `h`: positions with sum `m - g`
  have big : 2 * h + g + h + 1 ≤ m := by
    rw [← gh3]
    by_cases g5 : 6 ≤ g
    · nlinarith
    have g6 : g = 4 := by omega
    subst g6
    by_contra hc
    have : h = 3 ∨ h = 4 := by omega
    rcases this with rfl | rfl
    · have h12 : m = 12 := by omega
      subst h12
      have : k ≠ 7 := by omega
      interval_cases k <;> omega
    · have h16 : m = 16 := by omega
      subst h16
      interval_cases k <;> omega
  obtain ⟨x, x1, x2, r, hr⟩ : ∃ x : ℕ, h < x ∧ x ≤ 2 * h ∧ (h : ℤ) ∣ l * x + 1 := by
    obtain ⟨u, w, huw⟩ : ∃ u w : ℤ, u * l + w * h = 1 := by
      obtain ⟨u, w, h'⟩ := Int.isCoprime_iff_gcd_eq_one.2 (show Int.gcd (l : ℤ) h = 1 by simpa [Int.gcd] using cop)
      exact ⟨u, w, h'⟩
    have n1 := Int.emod_nonneg (-u - 1) (show (h : ℤ) ≠ 0 by omega)
    have n2 := Int.emod_lt_of_pos (-u - 1) (show (0 : ℤ) < h by omega)
    have n3 := Int.emod_add_mul_ediv (-u - 1) h
    refine ⟨((-u - 1) % h).toNat + h + 1, by omega, by omega, w - l * ((-u - 1) / h) + l, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg n1]
    linear_combination l * n3 - huw
  obtain ⟨p, pp, pe, ph⟩ := Nat.Prime.not_coprime_iff_dvd.1 ce
  have px : ¬ p ∣ x := by
    intro hx
    have h1 : (p : ℤ) ∣ l * x + 1 := (Int.natCast_dvd_natCast.2 ph).trans ⟨r, hr⟩
    have h2 : (p : ℤ) ∣ 1 := (dvd_add_right ((Int.natCast_dvd_natCast.2 hx).mul_left _)).1 h1
    exact pp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h2))
  have sum : ∀ x' : ℕ, 0 < x' → x' ≤ 3 * h → ¬ p ∣ x' → (h : ℤ) ∣ l * x' + 1 → Pos m k e x' (m - g - x') := by
    rintro x' h1 h2 h3 ⟨r, hr⟩
    refine pos_sum h1 (by omega) (by omega) (by omega) ⟨r - 1, ?_⟩ fun h => h3 (pe.trans h)
    rw [hlz, Nat.cast_sub (by omega), hgz]
    linear_combination (g : ℤ) * hr
  refine ⟨_, _, _, _, _, _, sum (x - h) (by omega) (by omega) (fun h' => px ?_) ⟨r - l, ?_⟩,
    sum x (by omega) (by omega) px ⟨r, hr⟩, sum (x + h) (by omega) (by omega) (fun h' => px ?_) ⟨r + l, ?_⟩,
    by omega, by omega, by omega, by omega⟩
  · have := Nat.dvd_add h' ph
    rwa [Nat.sub_add_cancel x1.le] at this
  · rw [Nat.cast_sub x1.le]; linear_combination hr
  · exact (Nat.dvd_add_left ph).1 h'
  · push_cast; linear_combination hr

end PairLine
