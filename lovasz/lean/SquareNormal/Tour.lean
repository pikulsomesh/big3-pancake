import SquareNormal.Detour

/-! The closed word with detours. `p = 2 * i + 3`, `j = 1 + p * j₁`, `|⟨bc⟩ : ⟨bc⟩ ∩ ⟨t⟩| = i + 2 + p * m`. The word has
`4 * (i + 2 + p * m) * p` letters, meets every coset of the powers of `s = t ^ p`, and ends at `s ^ (-E)` times its start,
with `E = 1 + j₁ + p * m * (2 + p * j₁)`. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- What the whole word visits. -/
def Tv (a b c t : G) (j : ℤ) (i l : ℕ) : Set G := {v |
  (∃ r r' : ℕ, r + r' = i ∧ v ∈ Arc a b c t j l (i + 3 + r) (i + 3 + r + (1 - l) * (1 + j) - 2) ∪ LD a b c t j l (i + 3 + r) r r') ∨
  (∃ r r' : ℕ, r + r' = i ∧ v ∈ Arc a b c t j l (r + 2) (r + 2 - l * (1 + j)) ∪ RD a b c t j (r + 2 - l * (1 + j)) r r') ∨
  v ∈ Arc a b c t j l 1 (1 - l * (1 + j))}

namespace Str
variable {a b c t : G} {j : ℤ} (S : Str a b c t j)
include S

omit S in
lemma Az_s (p x e w : ℤ) : Az b c t x (e + p * w) = (t ^ p) ^ w * Az b c t x e := by
  unfold Az; rw [← zpow_mul, ← mul_assoc, ← zpow_add, add_comm]
omit S in
lemma Bz_s (p x β w : ℤ) : Bz a b c t j x (β + p * w) = (t ^ p) ^ w * Bz a b c t j x β := by
  unfold Bz; rw [← zpow_mul, ← mul_assoc, ← mul_assoc, ← zpow_add]; congr 3; ring

/-- The whole word. -/
theorem tour (i m : ℕ) (j₁ : ℤ) (hj : j = 1 + (2 * i + 3) * j₁) :
    Seg a b c (t ^ (2 * i + 3 : ℤ)) (Tv a b c t j i (m * (2 * i + 3) + 1)) (Az b c t 1 (2 * i + 3))
      (-(1 + j₁ + (2 * i + 3) * m * (2 + (2 * i + 3) * j₁))) (Az b c t 1 (2 * i + 3))
      (4 * (i + 2 + (2 * i + 3) * m) * (2 * i + 3)) := by
  set p : ℤ := 2 * i + 3 with hp
  set l : ℕ := m * (2 * i + 3) + 1 with hl
  have hl1 : 1 ≤ l := by omega
  have hlz : (l : ℤ) = m * p + 1 := by rw [hl, hp]; push_cast; ring
  set w : ℤ := -(m * (2 + p * j₁)) with hw
  have key : ∀ e : ℤ, e + (1 - l) * (1 + j) - 1 = e - 1 + p * w := by
    intro e; rw [hlz, hj, hw]; ring
  -- the rounds with a left detour
  have P1 : ∀ n : ℕ, n ≤ i + 1 → Seg a b c (t ^ p) {v | ∃ ν : ℕ, ν < n ∧
      v ∈ Arc a b c t j l (p - ν) (p - ν + (1 - l) * (1 + j) - 2) ∪ LD a b c t j l (p - ν) (i - ν) ν}
      (Az b c t 1 p) (n * w) (Az b c t 1 (p - n)) (n * (4 * l + 4 * i + 6)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul, sub_zero, zero_mul]
      exact (Seg.nil _).mono (by rintro v ⟨ν, h, -⟩; omega)
    | succ n ih =>
      intro hn
      have h1 := S.round1 (s := t ^ p) l hl1 (p - n) (i - n) n
      rw [key, show 4 * l + 4 * (i - n) + 4 * n + 6 = 4 * l + 4 * i + 6 by omega] at h1
      have h2 := h1.tail w (Az_s p 1 (p - n - 1) w)
      have h3 := (ih (by omega)).trans h2
      rw [show (n : ℤ) * w + (0 + w) = ((n + 1 : ℕ) : ℤ) * w by push_cast; ring,
        show p - n - 1 = p - ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        show n * (4 * l + 4 * i + 6) + (4 * l + 4 * i + 6) = (n + 1) * (4 * l + 4 * i + 6) by ring] at h3
      refine h3.mono ?_
      rintro v ⟨ν, hν, hv⟩
      by_cases h0 : ν = n
      · subst h0; exact Or.inr hv
      · exact Or.inl ⟨ν, by omega, hv⟩
  -- the rounds with a right detour
  have P2 : ∀ n : ℕ, n ≤ i + 1 → Seg a b c (t ^ p) {v | ∃ ν : ℕ, ν < n ∧
      v ∈ Arc a b c t j l (i + 2 - ν) (i + 2 - ν - l * (1 + j)) ∪ RD a b c t j (i + 2 - ν - l * (1 + j)) (i - ν) ν}
      (Az b c t 1 (i + 2)) (n * w) (Az b c t 1 (i + 2 - n)) (n * (4 * l + 4 * i + 6)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul, sub_zero, zero_mul]
      exact (Seg.nil _).mono (by rintro v ⟨ν, h, -⟩; omega)
    | succ n ih =>
      intro hn
      have h1 := S.round2 (s := t ^ p) l hl1 (i + 2 - n) (i - n) n
      rw [key, show 4 * l + 4 * (i - n) + 4 * n + 6 = 4 * l + 4 * i + 6 by omega] at h1
      have h2 := h1.tail w (Az_s p 1 (i + 2 - n - 1) w)
      have h3 := (ih (by omega)).trans h2
      rw [show (n : ℤ) * w + (0 + w) = ((n + 1 : ℕ) : ℤ) * w by push_cast; ring,
        show (i : ℤ) + 2 - n - 1 = i + 2 - ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        show n * (4 * l + 4 * i + 6) + (4 * l + 4 * i + 6) = (n + 1) * (4 * l + 4 * i + 6) by ring] at h3
      refine h3.mono ?_
      rintro v ⟨ν, hν, hv⟩
      by_cases h0 : ν = n
      · subst h0; exact Or.inr hv
      · exact Or.inl ⟨ν, by omega, hv⟩
  have h1 := P1 (i + 1) (le_refl _)
  have h2 := P2 (i + 1) (le_refl _)
  have h3 := S.round3 (s := t ^ p) l hl1 1
  rw [show p - ((i + 1 : ℕ) : ℤ) = i + 2 by rw [hp]; push_cast; ring] at h1
  rw [show (i : ℤ) + 2 - ((i + 1 : ℕ) : ℤ) = 1 by push_cast; ring] at h2
  have e3 : (1 : ℤ) - l * (1 + j) + 1 = p + p * (w - j₁ - 1) := by rw [hlz, hj, hw]; ring
  rw [e3] at h3
  have h4 := h3.tail (w - j₁ - 1) (Az_s p 1 p (w - j₁ - 1))
  have h := (h1.trans h2).trans h4
  have e5 : ((i + 1 : ℕ) : ℤ) * w + ((i + 1 : ℕ) : ℤ) * w + (0 + (w - j₁ - 1)) = -(1 + j₁ + p * m * (2 + p * j₁)) := by
    have : ((i + 1 : ℕ) : ℤ) * w + ((i + 1 : ℕ) : ℤ) * w + w = p * w := by rw [hp]; push_cast; ring
    have h6 : ((i + 1 : ℕ) : ℤ) * w + ((i + 1 : ℕ) : ℤ) * w + (0 + (w - j₁ - 1)) = p * w - j₁ - 1 := by
      rw [← this]; ring
    rw [h6, hw]; ring
  have e6 : (i + 1) * (4 * l + 4 * i + 6) + (i + 1) * (4 * l + 4 * i + 6) + 4 * l = 4 * (i + 2 + (2 * i + 3) * m) * (2 * i + 3) := by
    rw [hl]; ring
  rw [e5, e6] at h
  refine h.mono ?_
  rintro v (⟨r, r', hr, hv⟩ | ⟨r, r', hr, hv⟩ | hv)
  · refine Or.inl (Or.inl ⟨r', by omega, ?_⟩)
    rw [show p - (r' : ℤ) = i + 3 + r by rw [hp, ← hr]; push_cast; ring, show i - r' = r by omega]
    exact hv
  · refine Or.inl (Or.inr ⟨r', by omega, ?_⟩)
    rw [show (i : ℤ) + 2 - r' = r + 2 by rw [← hr]; push_cast; ring, show i - r' = r by omega]
    exact hv
  · exact Or.inr hv

end Str
end SquareNormal
