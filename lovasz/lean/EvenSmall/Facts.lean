import Mathlib.Tactic

/-! Arithmetic of the cuts on the double cover, for `n ≥ 5`. -/

namespace EvenSmall

/-- A lower bound for the cut of a set of points with `p` pairs and `x` single points, `2p ≤ n`. -/
def G (n p x : ℕ) : ℕ :=
  if p = 0 then
    if x = 0 then 0 else if x = 1 then n else if x = 2 then 2 * n - 1 else
    if x = 3 then 3 * n - 3 else if x = 4 then 4 * n - 6 else 5 * n - 11
  else if 2 * p + x = 2 then 2 * n - 2 else if 2 * p + x = 3 then 3 * n - 4 else
    if 2 * p + x = 4 then 4 * n - 8 else 5 * n - 13

/-- The same for any number of pairs, where `y` single points are outside. -/
def Gc (n p x y : ℕ) : ℕ := if 2 * p ≤ n then G n p x else G n (n - p) y

/-- What is used about the cut of a set with `a` vertices over pairs and `o` other vertices. `c` is a
lower bound for twice the cut. -/
structure Facts (n a o c : ℕ) : Prop where
  A3 : 3 ≤ a + o → 10 * n ≤ 2 * c + 5 * a + 11
  F4 : 4 ≤ a + o → 10 * n ≤ 2 * c + 5 * a + 6
  U5 : 5 ≤ a + o → 10 * n ≤ 2 * c + 5 * a + 1
  U6 : 6 ≤ n → 6 ≤ a + o → 10 * n ≤ 2 * c + 5 * a
  U7 : 6 ≤ a + o → 3 ≤ o → a + 2 ≤ n → 16 * n ≤ 2 * c + 5 * a + 24
  Z3 : a = 0 → 3 ≤ o → 6 * n ≤ c + 6
  Z4 : a = 0 → 4 ≤ o → 8 * n ≤ c + 12
  W : a ≤ 1 → 4 ≤ a + o → 8 * n ≤ c + 16
  X : a ≤ 2 → 2 ≤ o → 4 ≤ a + o → 7 * n ≤ c + 14
  B1 : n = 5 → a = 1 → (2 ≤ o → 21 ≤ c) ∧ (3 ≤ o → 24 ≤ c) ∧ (4 ≤ o → 26 ≤ c)
  B2 : n = 5 → 2 ≤ a → a ≤ 3 → 12 ≤ c ∧ (1 ≤ o → 17 ≤ c) ∧ (2 ≤ o → 21 ≤ c) ∧ (3 ≤ o → 24 ≤ c)
  B4 : n = 5 → a = 4 → 12 ≤ c ∧ (1 ≤ o → 17 ≤ c) ∧ (2 ≤ o → 20 ≤ c)

lemma G_spec (n p x : ℕ) : ∃ v, G n p x = v ∧
    (p = 0 ∧ x = 0 ∧ v = 0 ∨ p = 0 ∧ x = 1 ∧ v = n ∨ p = 0 ∧ x = 2 ∧ v = 2 * n - 1 ∨
    p = 0 ∧ x = 3 ∧ v = 3 * n - 3 ∨ p = 0 ∧ x = 4 ∧ v = 4 * n - 6 ∨ p = 0 ∧ 5 ≤ x ∧ v = 5 * n - 11 ∨
    0 < p ∧ 2 * p + x = 2 ∧ v = 2 * n - 2 ∨ 0 < p ∧ 2 * p + x = 3 ∧ v = 3 * n - 4 ∨
    0 < p ∧ 2 * p + x = 4 ∧ v = 4 * n - 8 ∨ 0 < p ∧ 5 ≤ 2 * p + x ∧ v = 5 * n - 13) := by
  refine ⟨_, rfl, ?_⟩
  unfold G
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact Or.inl ⟨h1, h2, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, h3, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h4, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h5, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h6, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h7, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h8, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega, h9, rfl⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by omega, by omega, rfl⟩))))))))

set_option maxHeartbeats 4000000 in
theorem facts {n f m o y : ℕ} (hn : 5 ≤ n) (hfm : f ≤ m) (hm : m ≤ n) (he : 3 ≤ o + y) :
    Facts n (f + m) o (Gc n f o y + Gc n m o y) := by
  have go : ∀ p q : ℕ, p ≤ n → q ≤ n → (2 * f ≤ n ∧ p = f ∨ n < 2 * f ∧ p = n - f) →
      (2 * m ≤ n ∧ q = m ∨ n < 2 * m ∧ q = n - m) →
      Facts n (f + m) o (G n p (if 2 * f ≤ n then o else y) + G n q (if 2 * m ≤ n then o else y)) := by
    intro p q _ _ h1 h2
    obtain ⟨v, hv, hv'⟩ := G_spec n p (if 2 * f ≤ n then o else y)
    obtain ⟨v', hw, hw'⟩ := G_spec n q (if 2 * m ≤ n then o else y)
    rw [hv, hw]
    clear hv hw
    rcases h1 with ⟨h1, rfl⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, rfl⟩ | ⟨h2, h2'⟩
    · rw [ite_eq_left h1] at hv'; rw [ite_eq_left h2] at hw'
      rcases hv' with h | h | h | h | h | h | h | h | h | h <;>
        rcases hw' with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
        first | (exfalso; omega) | (constructor <;> intros <;> omega)
    · rw [ite_eq_left h1] at hv'; rw [ite_eq_right (not_le.2 h2)] at hw'
      rcases hv' with h | h | h | h | h | h | h | h | h | h <;>
        rcases hw' with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
        first | (exfalso; omega) | (constructor <;> intros <;> omega)
    · omega
    · rw [ite_eq_right (not_le.2 h1)] at hv'; rw [ite_eq_right (not_le.2 h2)] at hw'
      rcases hv' with h | h | h | h | h | h | h | h | h | h <;>
        rcases hw' with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
        first | (exfalso; omega) | (constructor <;> intros <;> omega)
  have := go (if 2 * f ≤ n then f else n - f) (if 2 * m ≤ n then m else n - m)
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
  unfold Gc
  split_ifs at this ⊢ <;> exact this

end EvenSmall
