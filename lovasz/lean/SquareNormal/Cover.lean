import SquareNormal.Tour

/-! The word with detours meets every coset, so it gives a Hamilton cycle. Also the two short words, one round without
a detour, for the other cases. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open scoped Classical

universe u
variable {G : Type u} [Group G]

namespace Str
variable {a b c t : G} {j : ℤ} (S : Str a b c t j)
include S

omit S in
lemma Lw_wrap {μ i₀ : ℤ} (h : (b * c) ^ μ = t ^ i₀) (x q : ℤ) : Lw b c (x + 2 * μ * q) = t ^ (i₀ * q) * Lw b c x := by
  unfold Lw
  rw [show (x + 2 * μ * q) / 2 = μ * q + x / 2 by rw [mul_assoc, Int.add_mul_ediv_left _ _ (by norm_num)]; ring,
    show (x + 2 * μ * q) % 2 = x % 2 by rw [mul_assoc, Int.add_mul_emod_self_left], zpow_add, zpow_mul, h, ← zpow_mul, mul_assoc]
omit S in
lemma Az_wrap {μ i₀ : ℤ} (h : (b * c) ^ μ = t ^ i₀) (x q e : ℤ) :
    Az b c t (x + 2 * μ * q) e = Az b c t x (e + i₀ * q) := by
  unfold Az; rw [Lw_wrap h, ← mul_assoc, ← zpow_add]
omit S in
lemma Bz_wrap {μ i₀ : ℤ} (h : (b * c) ^ μ = t ^ i₀) (h2 : t ^ (2 * i₀ + μ * (1 + j)) = 1) (x q β : ℤ) :
    Bz a b c t j (x + 2 * μ * q) β = Bz a b c t j x (β - i₀ * q) := by
  have e1 : sgm j (x + 2 * μ * q) = sgm j x + μ * (1 + j) * q := by
    unfold sgm
    rw [show (x + 2 * μ * q) / 2 = μ * q + x / 2 by rw [mul_assoc, Int.add_mul_ediv_left _ _ (by norm_num)]; ring,
      show (x + 2 * μ * q) % 2 = x % 2 by rw [mul_assoc, Int.add_mul_emod_self_left]]
    ring
  unfold Bz
  rw [Lw_wrap h, e1, ← mul_assoc, ← zpow_add,
    show β + (sgm j x + μ * (1 + j) * q) + i₀ * q = (β - i₀ * q + sgm j x) + (2 * i₀ + μ * (1 + j)) * q by ring,
    zpow_add, zpow_mul t (2 * i₀ + μ * (1 + j)), h2, one_zpow, mul_one]

section hits
variable {i m : ℕ} {j₁ i₀ i₁ : ℤ} (hj : j = 1 + (2 * i + 3) * j₁) (hi : i₀ = i + 1 + (2 * i + 3) * i₁)
  (h1 : (b * c) ^ (i + 2 + (2 * i + 3) * m : ℤ) = t ^ i₀) (h2 : t ^ (2 * i₀ + (i + 2 + (2 * i + 3) * m) * (1 + j)) = 1)
include hj hi h1

lemma hit_A (x e : ℤ) (hx : -(2 * i + 1) ≤ x) (hx' : x ≤ 2 * ((m * (2 * i + 3) + 1 : ℕ) : ℤ)) :
    Hit (t ^ (2 * i + 3 : ℤ)) (Tv a b c t j i (m * (2 * i + 3) + 1)) (Az b c t x e) := by
  have hp : (0 : ℤ) < 2 * i + 3 := by omega
  have ht : ∀ e₁ w : ℤ, Az b c t x e₁ ∈ Tv a b c t j i (m * (2 * i + 3) + 1) → e = e₁ + (2 * i + 3) * w →
      Hit (t ^ (2 * i + 3 : ℤ)) (Tv a b c t j i (m * (2 * i + 3) + 1)) (Az b c t x e) := by
    intro e₁ w h h'
    exact ⟨w, _, h, by rw [h', Az_s]⟩
  have ht' : ∀ e₁ w : ℤ, Az b c t (x + 2 * (i + 2 + (2 * i + 3) * m)) e₁ ∈ Tv a b c t j i (m * (2 * i + 3) + 1) →
      e = e₁ + i₀ + (2 * i + 3) * w →
      Hit (t ^ (2 * i + 3 : ℤ)) (Tv a b c t j i (m * (2 * i + 3) + 1)) (Az b c t x e) := by
    intro e₁ w h h'
    refine ⟨w, _, h, ?_⟩
    have := Az_wrap h1 x 1 e₁
    rw [mul_one, mul_one] at this
    rw [h', Az_s, this]
  by_cases h0 : 1 ≤ x
  · -- the base strip
    have e1 := Int.emod_nonneg (e - 1) hp.ne'
    have e2 := Int.emod_lt_of_pos (e - 1) hp
    have e3 := Int.emod_add_mul_ediv (e - 1) (2 * i + 3)
    set f := (e - 1) % (2 * i + 3) with hf
    set w := (e - 1) / (2 * i + 3) with hw
    have d : f = 0 ∨ (1 ≤ f ∧ f ≤ i + 1) ∨ (i + 2 ≤ f ∧ f ≤ 2 * i + 2) := by omega
    rcases d with d | ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact ht 1 w (Or.inr (Or.inr ⟨x, h0, hx', Or.inl rfl⟩)) (by linear_combination -e3 + d)
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, f = r + 1 := ⟨(f - 1).toNat, by omega⟩
      exact ht (r + 2) w (Or.inr (Or.inl ⟨r, i - r, by omega, Or.inl ⟨x, h0, hx', Or.inl rfl⟩⟩))
        (by linear_combination -e3 + hr)
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, f = i + 2 + r := ⟨(f - i - 2).toNat, by omega⟩
      exact ht (i + 3 + r) w (Or.inl ⟨r, i - r, by omega, Or.inl ⟨x, h0, hx', Or.inl rfl⟩⟩)
        (by linear_combination -e3 + hr)
  · have e1 := Int.emod_nonneg (e + (i + 1)) hp.ne'
    have e2 := Int.emod_lt_of_pos (e + (i + 1)) hp
    have e3 := Int.emod_add_mul_ediv (e + (i + 1)) (2 * i + 3)
    set f := (e + (i + 1)) % (2 * i + 3) with hf
    set w := (e + (i + 1)) / (2 * i + 3) with hw
    rcases lt_or_ge f (i + 2) with d | d
    · -- the label `-r₀`
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, f = i + 1 - r₀ := ⟨(i + 1 - f).toNat, by omega⟩
      by_cases hc : x ≤ -(2 * r₀)
      · obtain ⟨r', hr'⟩ : ∃ r' : ℕ, r₀ + r' = i := ⟨i - r₀, by omega⟩
        refine ht (r₀ + 2 - ((m * (2 * i + 3) + 1 : ℕ) : ℤ) * (1 + j) - r₀ * (1 + j)) (w + 2 * m + m * (2 * i + 3) * j₁ + j₁ + r₀ * j₁)
          (Or.inr (Or.inl ⟨r₀, r', hr', Or.inr (Or.inr (Or.inl ⟨x, by omega, hc, rfl⟩))⟩)) ?_
        rw [hj]; push_cast; linear_combination -e3 + hr₀
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, r₀ = r + 1 := ⟨r₀ - 1, by omega⟩
        obtain ⟨r', hr'⟩ : ∃ r' : ℕ, r + r' = i := ⟨i - r, by omega⟩
        refine ht' (i + 3 + r + (r' + 1) * (1 + j) - 1) (w - 2 - (r' + 1) * j₁ - i₁)
          (Or.inl ⟨r, r', hr', Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ?_, ?_, rfl⟩)))⟩) ?_
        · push_cast; nlinarith
        · push_cast; nlinarith
        · have hr2 : (r' : ℤ) = i - r := by omega
          rw [hj, hi, hr2]; subst hr; push_cast at hr₀; linear_combination -e3 + hr₀
    · -- the label `r + 1`
      obtain ⟨r, hr⟩ : ∃ r : ℕ, f = i + 2 + r := ⟨(f - i - 2).toNat, by omega⟩
      obtain ⟨r', hr'⟩ : ∃ r' : ℕ, r + r' = i := ⟨i - r, by omega⟩
      by_cases hc : -(2 * r') ≤ x
      · refine ht (r + 2 - ((m * (2 * i + 3) + 1 : ℕ) : ℤ) * (1 + j) + j) (w + 2 * m + m * (2 * i + 3) * j₁)
          (Or.inr (Or.inl ⟨r, r', hr', Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hc, by omega, rfl⟩)))⟩)) ?_
        rw [hj]; push_cast; linear_combination -e3 + hr
      · refine ht' (i + 3 + r) (w - 1 - i₁) (Or.inl ⟨r, r', hr', Or.inr (Or.inl ⟨_, ?_, ?_, rfl⟩)⟩) ?_
        · push_cast; nlinarith
        · push_cast; nlinarith
        · rw [hi]; linear_combination -e3 + hr

include h2

lemma hit_B (x β : ℤ) (hx : -(2 * i + 1) ≤ x) (hx' : x ≤ 2 * ((m * (2 * i + 3) + 1 : ℕ) : ℤ)) :
    Hit (t ^ (2 * i + 3 : ℤ)) (Tv a b c t j i (m * (2 * i + 3) + 1)) (Bz a b c t j x β) := by
  have hp : (0 : ℤ) < 2 * i + 3 := by omega
  have ht : ∀ e₁ w : ℤ, Bz a b c t j x e₁ ∈ Tv a b c t j i (m * (2 * i + 3) + 1) → β = e₁ + (2 * i + 3) * w →
      Hit (t ^ (2 * i + 3 : ℤ)) (Tv a b c t j i (m * (2 * i + 3) + 1)) (Bz a b c t j x β) := by
    intro e₁ w h h'
    exact ⟨w, _, h, by rw [h', Bz_s]⟩
  have ht' : ∀ e₁ w : ℤ, Bz a b c t j (x + 2 * (i + 2 + (2 * i + 3) * m)) e₁ ∈ Tv a b c t j i (m * (2 * i + 3) + 1) →
      β = e₁ - i₀ + (2 * i + 3) * w →
      Hit (t ^ (2 * i + 3 : ℤ)) (Tv a b c t j i (m * (2 * i + 3) + 1)) (Bz a b c t j x β) := by
    intro e₁ w h h'
    refine ⟨w, _, h, ?_⟩
    have := Bz_wrap (a := a) h1 h2 x 1 e₁
    rw [mul_one, mul_one] at this
    rw [h', Bz_s, this]
  by_cases h0 : 1 ≤ x
  · set L : ℤ := ((m * (2 * i + 3) + 1 : ℕ) : ℤ) with hL
    have e1 := Int.emod_nonneg (β + L * (1 + j) - 1) hp.ne'
    have e2 := Int.emod_lt_of_pos (β + L * (1 + j) - 1) hp
    have e3 := Int.emod_add_mul_ediv (β + L * (1 + j) - 1) (2 * i + 3)
    set f := (β + L * (1 + j) - 1) % (2 * i + 3) with hf
    set w := (β + L * (1 + j) - 1) / (2 * i + 3) with hw
    have d : f = 0 ∨ (1 ≤ f ∧ f ≤ i + 1) ∨ (i + 2 ≤ f ∧ f ≤ 2 * i + 2) := by omega
    rcases d with d | ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact ht (1 - L * (1 + j)) w (Or.inr (Or.inr ⟨x, h0, hx', Or.inr rfl⟩)) (by linear_combination -e3 + d)
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, f = r + 1 := ⟨(f - 1).toNat, by omega⟩
      exact ht (r + 2 - L * (1 + j)) w (Or.inr (Or.inl ⟨r, i - r, by omega, Or.inl ⟨x, h0, hx', Or.inr rfl⟩⟩))
        (by linear_combination -e3 + hr)
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, f = i + 2 + r := ⟨(f - i - 2).toNat, by omega⟩
      exact ht (i + 3 + r + (1 - L) * (1 + j) - 2) (w - j₁)
        (Or.inl ⟨r, i - r, by omega, Or.inl ⟨x, h0, hx', Or.inr rfl⟩⟩)
        (by linear_combination -e3 + hr - hj)
  · have e1 := Int.emod_nonneg β hp.ne'
    have e2 := Int.emod_lt_of_pos β hp
    have e3 := Int.emod_add_mul_ediv β (2 * i + 3)
    set g := β % (2 * i + 3) with hg
    set w := β / (2 * i + 3) with hw
    rcases lt_or_ge g (i + 1) with d | d
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, g = r := ⟨g.toNat, by omega⟩
      obtain ⟨r', hr'⟩ : ∃ r' : ℕ, r + r' = i := ⟨i - r, by omega⟩
      by_cases hc : -(2 * r) ≤ x
      · refine ht (r + 2 - ((m * (2 * i + 3) + 1 : ℕ) : ℤ) * (1 + j)) (w + 2 * m + m * (2 * i + 3) * j₁ + j₁)
          (Or.inr (Or.inl ⟨r, r', hr', Or.inr (Or.inl ⟨x, hc, by omega, rfl⟩)⟩)) ?_
        rw [hj]; push_cast; linear_combination -e3 + hr
      · refine ht' (i + 3 + r + (1 - ((m * (2 * i + 3) + 1 : ℕ) : ℤ)) * (1 + j) - 2)
          (w + 2 * m + m * (2 * i + 3) * j₁ + i₁)
          (Or.inl ⟨r, r', hr', Or.inr (Or.inr (Or.inr (Or.inr ⟨_, ?_, ?_, rfl⟩)))⟩) ?_
        · push_cast; nlinarith
        · push_cast; nlinarith
        · rw [hj, hi]; push_cast; linear_combination -e3 + hr
    · obtain ⟨r', hr'⟩ : ∃ r' : ℕ, g = i + 1 + r' := ⟨(g - i - 1).toNat, by omega⟩
      by_cases hc : x ≤ -(2 * r')
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, r + r' = i := ⟨i - r', by omega⟩
        refine ht (r + 2 - ((m * (2 * i + 3) + 1 : ℕ) : ℤ) * (1 + j) + (r' + 1) * (1 + j) - 1)
          (w + 2 * m + m * (2 * i + 3) * j₁ + j₁ - (r' + 1) * j₁)
          (Or.inr (Or.inl ⟨r, r', hr, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, by omega, hc, rfl⟩)))⟩)) ?_
        have hr2 : (r : ℤ) = i - r' := by omega
        rw [hj, hr2]; push_cast; linear_combination -e3 + hr'
      · obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℕ, r' = r₁ + 1 := ⟨r' - 1, by omega⟩
        obtain ⟨r, hr⟩ : ∃ r : ℕ, r + r₁ = i := ⟨i - r₁, by omega⟩
        refine ht' (i + 3 + r - (((m * (2 * i + 3) + 1 : ℕ) : ℤ) + r) * (1 + j) - 1)
          (w + 2 * m + m * (2 * i + 3) * j₁ + (1 + r) * j₁ + i₁ + 1)
          (Or.inl ⟨r, r₁, hr, Or.inr (Or.inr (Or.inl ⟨_, ?_, ?_, rfl⟩))⟩) ?_
        · push_cast; nlinarith
        · push_cast; nlinarith
        · have hr2 : (r : ℤ) = i - r₁ := by omega
          rw [hj, hi, hr2]; subst hr₁; push_cast at hr' ⊢; linear_combination -e3 + hr'

end hits

end Str
end SquareNormal
