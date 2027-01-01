import SquareNormal.Strip

/-! Detours. A detour replaces the letter `a` between the two lines and visits `4 * (r + r') + 6` further elements.
With `p = 2 * (r + r') + 3` and `s = t ^ p` they fill the part of the columns that the base cycle leaves out. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- What the right detour visits. -/
def RD (a b c t : G) (j β : ℤ) (r r' : ℕ) : Set G := {v |
  (∃ x : ℤ, -(2 * r) ≤ x ∧ x ≤ 1 ∧ v = Bz a b c t j x β) ∨
  (∃ x : ℤ, -(2 * r + 2 * r' + 1) ≤ x ∧ x ≤ -(2 * r) ∧ v = Az b c t x (β - r * (1 + j))) ∨
  (∃ x : ℤ, -(2 * r + 2 * r' + 1) ≤ x ∧ x ≤ -(2 * r') ∧ v = Bz a b c t j x (β + (r' + 1) * (1 + j) - 1)) ∨
  (∃ x : ℤ, -(2 * r') ≤ x ∧ x ≤ 0 ∧ v = Az b c t x (β + j))}

/-- What the left detour visits. -/
def LD (a b c t : G) (j l e : ℤ) (r r' : ℕ) : Set G := {v |
  (∃ x : ℤ, 2 * l ≤ x ∧ x ≤ 2 * l + 2 * r + 1 ∧ v = Az b c t x e) ∨
  (∃ x : ℤ, 2 * l + 2 * r + 1 ≤ x ∧ x ≤ 2 * l + 2 * r + 2 * r' + 2 ∧
    v = Bz a b c t j x (e - (l + r) * (1 + j) - 1)) ∨
  (∃ x : ℤ, 2 * l + 2 * r' + 1 ≤ x ∧ x ≤ 2 * l + 2 * r + 2 * r' + 2 ∧
    v = Az b c t x (e + (r' + 1) * (1 + j) - 1)) ∨
  (∃ x : ℤ, 2 * l + 1 ≤ x ∧ x ≤ 2 * l + 2 * r' + 1 ∧ v = Bz a b c t j x (e + (1 - l) * (1 + j) - 2))}

/-- The part of the base strip that a round visits. -/
def Arc (a b c t : G) (j : ℤ) (l : ℕ) (e β : ℤ) : Set G :=
  {v | ∃ x : ℤ, 1 ≤ x ∧ x ≤ 2 * l ∧ (v = Az b c t x e ∨ v = Bz a b c t j x β)}

namespace Str
variable {a b c t : G} {j : ℤ} (S : Str a b c t j) {s : G}
include S

lemma rdet (β : ℤ) (r r' : ℕ) :
    Seg a b c s (RD a b c t j β r r') (Bz a b c t j 1 β) 0 (Az b c t 1 (β + j)) (4 * r + 4 * r' + 7) := by
  have h1 := S.runBl (s := s) 1 β (2 * r + 1)
  rw [show (1 : ℤ) - ((2 * r + 1 : ℕ) : ℤ) = -(2 * r) by push_cast; ring] at h1
  have h2 := S.rungB (s := s) (-(2 * r)) β
  rw [show (-(2 * r) : ℤ) = 2 * (-r) by ring, sgm_even, show β + -(r : ℤ) * (1 + j) = β - r * (1 + j) by ring,
    show (2 * (-r) : ℤ) = -(2 * r) by ring] at h2
  have h3 := S.runAl (s := s) (-(2 * r)) (β - r * (1 + j)) (2 * r' + 1)
  rw [show (-(2 * r) : ℤ) - ((2 * r' + 1 : ℕ) : ℤ) = -(2 * r + 2 * r' + 1) by push_cast; ring] at h3
  have h4 := S.rungA (s := s) (-(2 * r + 2 * r' + 1)) (β - r * (1 + j))
  have e4 : β - r * (1 + j) - sgm j (-(2 * r + 2 * r' + 1)) = β + (r' + 1) * (1 + j) - 1 := by
    rw [show (-(2 * r + 2 * r' + 1) : ℤ) = 2 * (-(r + r' + 1)) + 1 by ring, sgm_odd]; ring
  rw [e4] at h4
  have h5 := S.runBr (s := s) (-(2 * r + 2 * r' + 1)) (β + (r' + 1) * (1 + j) - 1) (2 * r + 1)
  rw [show (-(2 * r + 2 * r' + 1) : ℤ) + ((2 * r + 1 : ℕ) : ℤ) = -(2 * r') by push_cast; ring] at h5
  have h6 := S.rungB (s := s) (-(2 * r')) (β + (r' + 1) * (1 + j) - 1)
  have e6 : β + (r' + 1) * (1 + j) - 1 + sgm j (-(2 * r')) = β + j := by
    rw [show (-(2 * r') : ℤ) = 2 * (-r') by ring, sgm_even]; ring
  rw [e6] at h6
  have h7 := S.runAr (s := s) (-(2 * r')) (β + j) (2 * r' + 1)
  rw [show (-(2 * r') : ℤ) + ((2 * r' + 1 : ℕ) : ℤ) = 1 by push_cast; ring] at h7
  have h := (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7
  rw [show 2 * r + 1 + 1 + (2 * r' + 1) + 1 + (2 * r + 1) + 1 + (2 * r' + 1) = 4 * r + 4 * r' + 7 by ring] at h
  simp only [add_zero] at h
  refine h.mono ?_
  rintro v (⟨x, hx, hx', rfl⟩ | ⟨x, hx, hx', rfl⟩ | ⟨x, hx, hx', rfl⟩ | ⟨x, hx, hx', rfl⟩)
  · by_cases h0 : x = -(2 * r)
    · subst h0; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨1 - x, by omega, by push_cast; omega, by rw [sub_sub_cancel]⟩)))))
  · by_cases h0 : x = -(2 * r + 2 * r' + 1)
    · subst h0; exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨-(2 * r) - x, by omega, by push_cast; omega, by rw [sub_sub_cancel]⟩))))
  · by_cases h0 : x = -(2 * r')
    · subst h0; exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl (Or.inr
        ⟨x + (2 * r + 2 * r' + 1), by omega, by push_cast; omega, by congr 1; ring⟩))
  · exact Or.inr ⟨x + 2 * r', by omega, by push_cast; omega, by congr 1; ring⟩

lemma ldet (l e : ℤ) (r r' : ℕ) : Seg a b c s (LD a b c t j l e r r') (Az b c t (2 * l) e) 0
    (Bz a b c t j (2 * l) (e + (1 - l) * (1 + j) - 2)) (4 * r + 4 * r' + 7) := by
  have h1 := S.runAr (s := s) (2 * l) e (2 * r + 1)
  rw [show 2 * l + ((2 * r + 1 : ℕ) : ℤ) = 2 * l + 2 * r + 1 by push_cast; ring] at h1
  have h2 := S.rungA (s := s) (2 * l + 2 * r + 1) e
  have e2 : e - sgm j (2 * l + 2 * r + 1) = e - (l + r) * (1 + j) - 1 := by
    rw [show 2 * l + 2 * r + 1 = 2 * (l + r) + 1 by ring, sgm_odd]; ring
  rw [e2] at h2
  have h3 := S.runBr (s := s) (2 * l + 2 * r + 1) (e - (l + r) * (1 + j) - 1) (2 * r' + 1)
  rw [show 2 * l + 2 * r + 1 + ((2 * r' + 1 : ℕ) : ℤ) = 2 * l + 2 * r + 2 * r' + 2 by push_cast; ring] at h3
  have h4 := S.rungB (s := s) (2 * l + 2 * r + 2 * r' + 2) (e - (l + r) * (1 + j) - 1)
  have e4 : e - (l + r) * (1 + j) - 1 + sgm j (2 * l + 2 * r + 2 * r' + 2) = e + (r' + 1) * (1 + j) - 1 := by
    rw [show 2 * l + 2 * r + 2 * r' + 2 = 2 * (l + r + r' + 1) by ring, sgm_even]; ring
  rw [e4] at h4
  have h5 := S.runAl (s := s) (2 * l + 2 * r + 2 * r' + 2) (e + (r' + 1) * (1 + j) - 1) (2 * r + 1)
  rw [show 2 * l + 2 * r + 2 * r' + 2 - ((2 * r + 1 : ℕ) : ℤ) = 2 * l + 2 * r' + 1 by push_cast; ring] at h5
  have h6 := S.rungA (s := s) (2 * l + 2 * r' + 1) (e + (r' + 1) * (1 + j) - 1)
  have e6 : e + (r' + 1) * (1 + j) - 1 - sgm j (2 * l + 2 * r' + 1) = e + (1 - l) * (1 + j) - 2 := by
    rw [show 2 * l + 2 * r' + 1 = 2 * (l + r') + 1 by ring, sgm_odd]; ring
  rw [e6] at h6
  have h7 := S.runBl (s := s) (2 * l + 2 * r' + 1) (e + (1 - l) * (1 + j) - 2) (2 * r' + 1)
  rw [show 2 * l + 2 * r' + 1 - ((2 * r' + 1 : ℕ) : ℤ) = 2 * l by push_cast; ring] at h7
  have h := (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7
  rw [show 2 * r + 1 + 1 + (2 * r' + 1) + 1 + (2 * r + 1) + 1 + (2 * r' + 1) = 4 * r + 4 * r' + 7 by ring] at h
  simp only [add_zero] at h
  refine h.mono ?_
  rintro v (⟨x, hx, hx', rfl⟩ | ⟨x, hx, hx', rfl⟩ | ⟨x, hx, hx', rfl⟩ | ⟨x, hx, hx', rfl⟩)
  · by_cases h0 : x = 2 * l + 2 * r + 1
    · subst h0; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨x - 2 * l, by omega, by push_cast; omega, by congr 1; ring⟩)))))
  · by_cases h0 : x = 2 * l + 2 * r + 2 * r' + 2
    · subst h0; exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨x - (2 * l + 2 * r + 1), by omega, by push_cast; omega, by congr 1; ring⟩))))
  · by_cases h0 : x = 2 * l + 2 * r' + 1
    · subst h0; exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl (Or.inr
        ⟨2 * l + 2 * r + 2 * r' + 2 - x, by omega, by push_cast; omega, by rw [sub_sub_cancel]⟩))
  · exact Or.inr ⟨2 * l + 2 * r' + 1 - x, by omega, by push_cast; omega, by rw [sub_sub_cancel]⟩

/-- A round with a left detour. -/
lemma round1 (l : ℕ) (hl : 1 ≤ l) (e : ℤ) (r r' : ℕ) :
    Seg a b c s (Arc a b c t j l e (e + (1 - l) * (1 + j) - 2) ∪ LD a b c t j l e r r') (Az b c t 1 e) 0
      (Az b c t 1 (e + (1 - l) * (1 + j) - 1)) (4 * l + 4 * r + 4 * r' + 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have h1 := S.runAr (s := s) 1 e (2 * m + 1)
  rw [show (1 : ℤ) + ((2 * m + 1 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at h1
  have h2 := S.ldet (s := s) ((m + 1 : ℕ) : ℤ) e r r'
  have h3 := S.runBl (s := s) (2 * ((m + 1 : ℕ) : ℤ)) (e + (1 - ((m + 1 : ℕ) : ℤ)) * (1 + j) - 2) (2 * m + 1)
  rw [show 2 * ((m + 1 : ℕ) : ℤ) - ((2 * m + 1 : ℕ) : ℤ) = 1 by push_cast; ring] at h3
  have h4 := S.rungB (s := s) 1 (e + (1 - ((m + 1 : ℕ) : ℤ)) * (1 + j) - 2)
  have e4 : e + (1 - ((m + 1 : ℕ) : ℤ)) * (1 + j) - 2 + sgm j 1 = e + (1 - ((m + 1 : ℕ) : ℤ)) * (1 + j) - 1 := by
    have := sgm_odd j 0
    rw [mul_zero, zero_add, zero_mul, zero_add] at this
    rw [this]; ring
  rw [e4] at h4
  have h := ((h1.trans h2).trans h3).trans h4
  rw [show 2 * m + 1 + (4 * r + 4 * r' + 7) + (2 * m + 1) + 1 = 4 * (m + 1) + 4 * r + 4 * r' + 6 by ring] at h
  simp only [add_zero] at h
  refine h.mono ?_
  rintro v (⟨x, hx, hx', rfl | rfl⟩ | hv)
  · by_cases h0 : x = 2 * ((m + 1 : ℕ) : ℤ)
    · subst h0; exact Or.inl (Or.inl (Or.inr (Or.inl ⟨_, le_refl _, by omega, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl ⟨x - 1, by omega, by push_cast at hx' h0 ⊢; omega, by congr 1; ring⟩))
  · by_cases h0 : x = 1
    · subst h0; exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨2 * ((m + 1 : ℕ) : ℤ) - x, by omega, by push_cast at hx' ⊢; omega, by rw [sub_sub_cancel]⟩)
  · exact Or.inl (Or.inl (Or.inr hv))

/-- A round with a right detour. -/
lemma round2 (l : ℕ) (hl : 1 ≤ l) (e : ℤ) (r r' : ℕ) :
    Seg a b c s (Arc a b c t j l e (e - l * (1 + j)) ∪ RD a b c t j (e - l * (1 + j)) r r') (Az b c t 1 e) 0
      (Az b c t 1 (e + (1 - l) * (1 + j) - 1)) (4 * l + 4 * r + 4 * r' + 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have h1 := S.runAr (s := s) 1 e (2 * m + 1)
  rw [show (1 : ℤ) + ((2 * m + 1 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at h1
  have h2 := S.rungA (s := s) (2 * ((m + 1 : ℕ) : ℤ)) e
  rw [sgm_even] at h2
  have h3 := S.runBl (s := s) (2 * ((m + 1 : ℕ) : ℤ)) (e - ((m + 1 : ℕ) : ℤ) * (1 + j)) (2 * m + 1)
  rw [show 2 * ((m + 1 : ℕ) : ℤ) - ((2 * m + 1 : ℕ) : ℤ) = 1 by push_cast; ring] at h3
  have h4 := S.rdet (s := s) (e - ((m + 1 : ℕ) : ℤ) * (1 + j)) r r'
  rw [show e - ((m + 1 : ℕ) : ℤ) * (1 + j) + j = e + (1 - ((m + 1 : ℕ) : ℤ)) * (1 + j) - 1 by ring] at h4
  have h := ((h1.trans h2).trans h3).trans h4
  rw [show 2 * m + 1 + 1 + (2 * m + 1) + (4 * r + 4 * r' + 7) = 4 * (m + 1) + 4 * r + 4 * r' + 6 by ring] at h
  simp only [add_zero] at h
  refine h.mono ?_
  rintro v (⟨x, hx, hx', rfl | rfl⟩ | hv)
  · by_cases h0 : x = 2 * ((m + 1 : ℕ) : ℤ)
    · subst h0; exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inl (Or.inl ⟨x - 1, by omega, by push_cast at hx' h0 ⊢; omega, by congr 1; ring⟩))
  · by_cases h0 : x = 1
    · subst h0; exact Or.inr (Or.inl ⟨1, by omega, le_refl _, rfl⟩)
    · exact Or.inl (Or.inr ⟨2 * ((m + 1 : ℕ) : ℤ) - x, by omega, by push_cast at hx' ⊢; omega, by rw [sub_sub_cancel]⟩)
  · exact Or.inr hv

/-- A round without a detour. -/
lemma round3 (l : ℕ) (hl : 1 ≤ l) (e : ℤ) :
    Seg a b c s (Arc a b c t j l e (e - l * (1 + j))) (Az b c t 1 e) 0
      (Az b c t 1 (e - l * (1 + j) + 1)) (4 * l) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have h1 := S.runAr (s := s) 1 e (2 * m + 1)
  rw [show (1 : ℤ) + ((2 * m + 1 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at h1
  have h2 := S.rungA (s := s) (2 * ((m + 1 : ℕ) : ℤ)) e
  rw [sgm_even] at h2
  have h3 := S.runBl (s := s) (2 * ((m + 1 : ℕ) : ℤ)) (e - ((m + 1 : ℕ) : ℤ) * (1 + j)) (2 * m + 1)
  rw [show 2 * ((m + 1 : ℕ) : ℤ) - ((2 * m + 1 : ℕ) : ℤ) = 1 by push_cast; ring] at h3
  have h4 := S.rungB (s := s) 1 (e - ((m + 1 : ℕ) : ℤ) * (1 + j))
  have e4 : sgm j 1 = 1 := by
    have := sgm_odd j 0
    rwa [mul_zero, zero_add, zero_mul, zero_add] at this
  rw [e4] at h4
  have h := ((h1.trans h2).trans h3).trans h4
  rw [show 2 * m + 1 + 1 + (2 * m + 1) + 1 = 4 * (m + 1) by ring] at h
  simp only [add_zero] at h
  refine h.mono ?_
  rintro v ⟨x, hx, hx', rfl | rfl⟩
  · by_cases h0 : x = 2 * ((m + 1 : ℕ) : ℤ)
    · subst h0; exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inl (Or.inl ⟨x - 1, by omega, by push_cast at hx' h0 ⊢; omega, by congr 1; ring⟩))
  · by_cases h0 : x = 1
    · subst h0; exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨2 * ((m + 1 : ℕ) : ℤ) - x, by omega, by push_cast at hx' ⊢; omega, by rw [sub_sub_cancel]⟩)

end Str
end SquareNormal
