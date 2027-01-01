import EvenSmall.Share

/-! The tree on the double cover, for degree `2n ≥ 10`: every block is paid in full, and the credits
of the vertices over pairs add up to `2n`, less than `3(n - 1)`. -/

namespace EvenSmall

universe u

open Finset HardCase Explode EvenAll ExplodeSharp
open Classical

set_option linter.unusedSectionVars false

/-- What a part with `z` vertices, `a` of them over pairs, gives to a block with `T` units of its
triples. -/
structure ShN (n z a : ℕ) (T x : ℚ) : Prop where
  light : z = 2 → a = 0 → (n : ℚ) - 2 ≤ x
  two : z = 2 → 1 ≤ a → (n : ℚ) - 1 ≤ x
  three0 : z = 3 → a = 0 → (n : ℚ) - 1 + T / 6 ≤ x
  three : z = 3 → 1 ≤ a → (n : ℚ) - 1 + T / 5 ≤ x
  four0 : z = 4 → a = 0 → (n : ℚ) - 1 + T / 3 ≤ x
  four : 4 ≤ z → z = 4 → 1 ≤ a → (n : ℚ) - 1 + 2 * T / 5 ≤ x
  five : 5 ≤ z → (n : ℚ) - 1 + 2 * T / 5 ≤ x

/-- Everything but two vertices without pairs pays `n - 1`. -/
lemma ShN.full {n z a : ℕ} {T x : ℚ} (h : ShN n z a T x) (hT : 0 ≤ T) (hz : 2 ≤ z)
    (hl : ¬ (z = 2 ∧ a = 0)) : (n : ℚ) - 1 ≤ x := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · rcases (by omega : z = 3 ∨ z = 4 ∨ 5 ≤ z) with h1 | h1 | h1
    · have := h.three0 h1 h0; linarith
    · have := h.four0 h1 h0; linarith
    · have := h.five h1; linarith
  · rcases (by omega : z = 2 ∨ z = 3 ∨ z = 4 ∨ 5 ≤ z) with h1 | h1 | h1 | h1
    · exact h.two h1 h0
    · have := h.three h1 h0; linarith
    · have := h.four h1.ge h1 h0; linarith
    · have := h.five h1; linarith

lemma ShN.ge {n z a : ℕ} {T x : ℚ} (h : ShN n z a T x) (hT : 0 ≤ T) (hz : 2 ≤ z) :
    (n : ℚ) - 2 ≤ x := by
  by_cases hl : z = 2 ∧ a = 0
  · exact h.light hl.1 hl.2
  · have := h.full hT hz hl; linarith

/-- One part with several vertices, and an odd number of single vertices. -/
lemma arith_odd {n a o a' z o2 c1 c2 : ℕ} {D T X x : ℚ} (hn : 6 ≤ n) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hX : a + 4 / 5 * D ≤ X) (F1 : Facts n a o c1) (F2 : Facts n (a + a') o2 c2)
    (h2 : o2 + (a + a') = a + o + z) (ha' : a' ≤ z) (hz : 2 ≤ z) (hc1 : (c1 : ℚ) ≤ 2 * (D + T))
    (hc2 : (c2 : ℚ) ≤ 2 * (D + (n * z - a' - T))) (sh : ShN n z a' T x) (hs : 3 ≤ a + o) :
    2 * ((n : ℚ) - 1) ≤ X + x := by
  have hn' : (6 : ℚ) ≤ n := by exact_mod_cast hn
  have f1 : (10 * n : ℚ) ≤ 2 * c1 + 5 * a + 11 := by exact_mod_cast F1.A3 hs
  have f2 : (10 * n : ℚ) ≤ 2 * c2 + 5 * (a + a') + 1 := by exact_mod_cast F2.U5 (by omega)
  by_cases hl : z = 2 ∧ a' = 0
  · have := sh.light hl.1 hl.2
    rw [hl.1, hl.2] at hc2
    rw [hl.2] at f2
    push_cast at hc2 f2
    linarith
  by_cases hbig : n ≤ a + 1
  · have h3 : (n : ℚ) ≤ a + 1 := by exact_mod_cast hbig
    have := sh.full hT hz hl
    linarith
  have hbig' : a + 2 ≤ n := by omega
  rcases Nat.eq_zero_or_pos a' with h0 | h0
  · rw [h0] at hc2 f2
    push_cast at hc2 f2
    rcases (by omega : z = 2 ∨ z = 3 ∨ z = 4 ∨ 5 ≤ z) with h1 | h1 | h1 | h1
    · exact absurd ⟨h1, h0⟩ hl
    · have := sh.three0 h1 h0
      have f3 : (16 * n : ℚ) ≤ 2 * c2 + 5 * (a + a') + 24 := by
        exact_mod_cast F2.U7 (by omega) (by omega) (by omega)
      rw [h0] at f3
      rw [h1] at hc2; push_cast at hc2 f3; linarith
    · have := sh.four0 h1 h0
      have f3 : (16 * n : ℚ) ≤ 2 * c2 + 5 * (a + a') + 24 := by
        exact_mod_cast F2.U7 (by omega) (by omega) (by omega)
      rw [h0] at f3
      rw [h1] at hc2; push_cast at hc2 f3; linarith
    · have := sh.five h1
      rcases Nat.eq_zero_or_pos a with h3 | h3
      · have f3 : (6 * n : ℚ) ≤ c1 + 6 := by exact_mod_cast F1.Z3 h3 (by omega)
        rw [h3] at hX; push_cast at hX; linarith
      · have h3 : (1 : ℚ) ≤ a := by exact_mod_cast h3
        linarith
  · have f4 : 3 ≤ z → (10 * n : ℚ) ≤ 2 * c2 + 5 * (a + a') := fun h => by
      exact_mod_cast F2.U6 hn (by omega)
    have h5 : (a' : ℚ) ≤ z := by exact_mod_cast ha'
    have h6 : (1 : ℚ) ≤ a' := by exact_mod_cast h0
    rcases (by omega : z = 2 ∨ z = 3 ∨ z = 4 ∨ 5 ≤ z) with h1 | h1 | h1 | h1
    · have := sh.two h1 h0
      rw [h1] at hc2 h5; push_cast at hc2 h5; linarith
    · have := sh.three h1 h0
      have f3 := f4 (by omega)
      rw [h1] at hc2 h5; push_cast at hc2 h5; linarith
    all_goals
      have : (n : ℚ) - 1 + 2 * T / 5 ≤ x := by
        first | exact sh.four h1.ge h1 h0 | exact sh.five h1
      rcases Nat.eq_zero_or_pos a with h3 | h3
      · have f3 : (6 * n : ℚ) ≤ c1 + 6 := by exact_mod_cast F1.Z3 h3 (by omega)
        rw [h3] at hX; push_cast at hX; linarith
      · have h3 : (1 : ℚ) ≤ a := by exact_mod_cast h3
        linarith

/-- Two vertices without pairs as the only part with several vertices, and an even number of single
vertices. -/
lemma arith_even {n a o o2 c2 : ℕ} {D T X x : ℚ} (hn : 6 ≤ n) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hX : a + 4 / 5 * D ≤ X) (F2 : Facts n a o2 c2) (h2 : o2 + a = a + o + 2)
    (hc2 : (c2 : ℚ) ≤ 2 * (D + (n * 2 - T))) (hx : (n : ℚ) - 2 ≤ x) (hs : 2 ≤ a + o) :
    (n : ℚ) - 1 ≤ X + x := by
  have hn' : (6 : ℚ) ≤ n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos a with h3 | h3
  · have f3 : (8 * n : ℚ) ≤ c2 + 12 := by exact_mod_cast F2.Z4 h3 (by omega)
    rw [h3] at hX; push_cast at hX; linarith
  · have h3 : (1 : ℚ) ≤ a := by exact_mod_cast h3
    linarith

/-- Two parts with several vertices, the first of them two vertices without pairs, and an even number
of single vertices. -/
lemma arith_two {n a o a' z o1 o2 c1 c2 : ℕ} {D T T' X x x' : ℚ} (hn : 6 ≤ n) (hT : 0 ≤ T)
    (hT' : 0 ≤ T') (hD : 0 ≤ D) (hX : a + 4 / 5 * D ≤ X) (F1 : Facts n a o1 c1)
    (F2 : Facts n (a + a') o2 c2) (h1 : o1 + a = a + o + 2) (h2 : o2 + (a + a') = a + o + z)
    (ha' : a' ≤ z) (hz : 2 ≤ z) (hc1 : (c1 : ℚ) ≤ 2 * (D + (n * 2 - T) + T'))
    (hc2 : (c2 : ℚ) ≤ 2 * (D + (n * z - a' - T') + T)) (hx : (n : ℚ) - 2 ≤ x)
    (sh : ShN n z a' T' x') (hs : 2 ≤ a + o) : 2 * ((n : ℚ) - 1) ≤ X + (x + x') := by
  have hn' : (6 : ℚ) ≤ n := by exact_mod_cast hn
  have hx' := sh.ge hT' hz
  by_cases ha : 2 ≤ a
  · have : (2 : ℚ) ≤ a := by exact_mod_cast ha
    linarith
  by_cases hl : z = 2 ∧ a' = 0
  · obtain ⟨rfl, rfl⟩ := hl
    have f1 : (8 * n : ℚ) ≤ c1 + 16 := by exact_mod_cast F1.W (by omega) (by omega)
    have f2 : (8 * n : ℚ) ≤ c2 + 16 := by exact_mod_cast F2.W (by omega) (by omega)
    have : (0 : ℚ) ≤ a := by positivity
    push_cast at hc2
    linarith
  have hx' := sh.full hT' hz hl
  rcases (by omega : a = 0 ∨ a = 1) with h0 | h0
  swap
  · rw [h0] at hX; push_cast at hX; linarith
  have f1 : (8 * n : ℚ) ≤ c1 + 12 := by exact_mod_cast F1.Z4 h0 (by omega)
  rw [h0] at hX; push_cast at hX
  by_cases h3 : z = 2
  · have f2 : (7 * n : ℚ) ≤ c2 + 14 := by exact_mod_cast F2.X (by omega) (by omega) (by omega)
    have h4 : (1 : ℚ) ≤ a' := by exact_mod_cast (by omega : 1 ≤ a')
    rw [h3] at hc2; push_cast at hc2; linarith
  · have h4 : (n : ℚ) - 1 + T' / 6 ≤ x' := by
      rcases Nat.eq_zero_or_pos a' with h5 | h5
      · rcases (by omega : z = 3 ∨ z = 4 ∨ 5 ≤ z) with h1 | h1 | h1
        · exact sh.three0 h1 h5
        · have := sh.four0 h1 h5; linarith
        · have := sh.five h1; linarith
      · rcases (by omega : z = 3 ∨ z = 4 ∨ 5 ≤ z) with h1 | h1 | h1
        · have := sh.three h1 h5; linarith
        · have := sh.four h1.ge h1 h5; linarith
        · have := sh.five h1; linarith
    linarith

/-- The same with the shares for `n ≥ 5`. -/
structure ShM (n z a : ℕ) (T x : ℚ) : Prop where
  light : z = 2 → a = 0 → (n : ℚ) - 2 ≤ x
  two : z = 2 → 1 ≤ a → (n : ℚ) - 1 ≤ x
  three0 : z = 3 → a = 0 → (n : ℚ) - 1 + r3 n * T ≤ x
  three : z = 3 → 1 ≤ a → (n : ℚ) - 1 + T / 5 ≤ x
  three5 : n = 5 → z = 3 → 2 ≤ a → (n : ℚ) - 1 + 2 * T / 5 ≤ x
  four0 : z = 4 → a = 0 → (n : ℚ) - 1 + r4 n * T ≤ x
  four : 4 ≤ z → z = 4 → 1 ≤ a → (n : ℚ) - 1 + 2 * T / 5 ≤ x
  five : 5 ≤ z → (n : ℚ) - 1 + 2 * T / 5 ≤ x

lemma ShM.toN {n z a : ℕ} {T x : ℚ} (h : ShM n z a T x) (hn : n ≠ 5) : ShN n z a T x := by
  refine ⟨h.light, h.two, fun h1 h2 => ?_, h.three, fun h1 h2 => ?_, h.four, h.five⟩
  · have := h.three0 h1 h2; rw [r3, ite_eq_right hn] at this; linarith
  · have := h.four0 h1 h2; rw [r4, ite_eq_right hn] at this; linarith

lemma ShM.full {n z a : ℕ} {T x : ℚ} (h : ShM n z a T x) (hT : 0 ≤ T) (hz : 2 ≤ z)
    (hl : ¬ (z = 2 ∧ a = 0)) : (n : ℚ) - 1 ≤ x := by
  by_cases h5 : n = 5
  · have e3 : r3 n = 1 / 9 := ite_eq_left h5
    have e4 : r4 n = 1 / 4 := ite_eq_left h5
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rcases (by omega : z = 3 ∨ z = 4 ∨ 5 ≤ z) with h1 | h1 | h1
      · have := h.three0 h1 h0; rw [e3] at this; linarith
      · have := h.four0 h1 h0; rw [e4] at this; linarith
      · have := h.five h1; linarith
    · rcases (by omega : z = 2 ∨ z = 3 ∨ z = 4 ∨ 5 ≤ z) with h1 | h1 | h1 | h1
      · exact h.two h1 h0
      · have := h.three h1 h0; linarith
      · have := h.four h1.ge h1 h0; linarith
      · have := h.five h1; linarith
  · exact (h.toN h5).full hT hz hl

lemma ShM.ge {n z a : ℕ} {T x : ℚ} (h : ShM n z a T x) (hT : 0 ≤ T) (hz : 2 ≤ z) :
    (n : ℚ) - 2 ≤ x := by
  by_cases hl : z = 2 ∧ a = 0
  · exact h.light hl.1 hl.2
  · have := h.full hT hz hl; linarith

lemma first5 {a o c : ℕ} (F : Facts 5 a o c) (h : 3 ≤ a + o) (ha : a ≤ 4) :
    a = 0 ∧ 24 ≤ c ∨ a = 1 ∧ 21 ≤ c ∨ a = 2 ∧ 17 ≤ c ∨ (a = 3 ∨ a = 4) ∧ 12 ≤ c := by
  have h0 := F.Z3
  have h1 := F.B1 rfl
  have h2 := F.B2 rfl
  have h4 := F.B4 rfl
  omega

/-- `arith_odd` for `n = 5`. -/
lemma arith_odd5 {a o a' z o2 c1 c2 : ℕ} {D T X x : ℚ} (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hX : a + 3 / 4 * D ≤ X) (F1 : Facts 5 a o c1) (F2 : Facts 5 (a + a') o2 c2)
    (h2 : o2 + (a + a') = a + o + z) (ha' : a' ≤ z) (hz : 2 ≤ z) (hc1 : (c1 : ℚ) ≤ 2 * (D + T))
    (hc2 : (c2 : ℚ) ≤ 2 * (D + (5 * z - a' - T))) (sh : ShM 5 z a' T x) (hs : 3 ≤ a + o) :
    (8 : ℚ) ≤ X + x := by
  have e3 : r3 5 = 1 / 9 := ite_eq_left rfl
  have e4 : r4 5 = 1 / 4 := ite_eq_left rfl
  have b1 := F2.B1 rfl
  have b2 := F2.B2 rfl
  have b4 := F2.B4 rfl
  have b0 := F2.Z4
  have b5 := F2.U5
  have hx := sh.ge hT hz
  push_cast at hx
  by_cases ha5 : 5 ≤ a
  · have : (5 : ℚ) ≤ a := by exact_mod_cast ha5
    linarith
  have f1 := first5 F1 hs (by omega)
  by_cases hl : z = 2 ∧ a' = 0
  · obtain ⟨rfl, rfl⟩ := hl
    push_cast at hc2
    have f2 : a = 0 ∧ 28 ≤ c2 ∨ a = 1 ∧ 26 ≤ c2 ∨ a = 2 ∧ 24 ≤ c2 ∨ a = 3 ∧ 21 ≤ c2 ∨
        a = 4 ∧ 20 ≤ c2 := by omega
    rcases f2 with ⟨rfl, f2⟩ | ⟨rfl, f2⟩ | ⟨rfl, f2⟩ | ⟨rfl, f2⟩ | ⟨rfl, f2⟩
    · have f1 : (24 : ℚ) ≤ c1 := by exact_mod_cast (by omega : 24 ≤ c1)
      have f2 : (28 : ℚ) ≤ c2 := by exact_mod_cast f2
      push_cast at hX; linarith
    · have f1 : (21 : ℚ) ≤ c1 := by exact_mod_cast (by omega : 21 ≤ c1)
      have f2 : (26 : ℚ) ≤ c2 := by exact_mod_cast f2
      push_cast at hX; linarith
    · have f1 : (17 : ℚ) ≤ c1 := by exact_mod_cast (by omega : 17 ≤ c1)
      have f2 : (24 : ℚ) ≤ c2 := by exact_mod_cast f2
      push_cast at hX; linarith
    · have f1 : (12 : ℚ) ≤ c1 := by exact_mod_cast (by omega : 12 ≤ c1)
      have f2 : (21 : ℚ) ≤ c2 := by exact_mod_cast f2
      push_cast at hX; linarith
    · have f1 : (12 : ℚ) ≤ c1 := by exact_mod_cast (by omega : 12 ≤ c1)
      have f2 : (20 : ℚ) ≤ c2 := by exact_mod_cast f2
      push_cast at hX; linarith
  have hx := sh.full hT hz hl
  push_cast at hx
  by_cases ha4 : 4 ≤ a
  · have : (4 : ℚ) ≤ a := by exact_mod_cast ha4
    linarith
  -- the numbers for the two cuts
  have g1 : a = 0 ∧ (24 : ℚ) ≤ c1 ∨ a = 1 ∧ (21 : ℚ) ≤ c1 ∨ a = 2 ∧ (17 : ℚ) ≤ c1 ∨
      a = 3 ∧ (12 : ℚ) ≤ c1 := by
    rcases f1 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h, by exact_mod_cast h'⟩
    · exact Or.inr (Or.inl ⟨h, by exact_mod_cast h'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, by exact_mod_cast h'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by exact_mod_cast h'⟩))
  have big : (4 : ℚ) + 2 * T / 5 ≤ x → (8 : ℚ) ≤ X + x := by
    intro h
    rcases g1 with ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ <;> push_cast at hX <;> linarith
  rcases (by omega : z = 2 ∨ z = 3 ∨ z = 4 ∨ 5 ≤ z) with rfl | rfl | rfl | h1
  · rcases (by omega : a' = 1 ∨ a' = 2) with rfl | rfl
    · have f2 : (17 : ℚ) ≤ c2 ∧ (a = 2 → (21 : ℚ) ≤ c2) ∧ (a = 1 → (24 : ℚ) ≤ c2) ∧
          (a = 0 → (26 : ℚ) ≤ c2) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> norm_cast <;> omega
      obtain ⟨q1, q2, q3, q4⟩ := f2
      rcases g1 with ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ <;> push_cast at hX hc2
      · have := q4 rfl; linarith
      · have := q3 rfl; linarith
      · have := q2 rfl; linarith
      · linarith
    · have f2 : (12 : ℚ) ≤ c2 ∧ (a = 2 → (17 : ℚ) ≤ c2) ∧ (a = 1 → (21 : ℚ) ≤ c2) ∧
          (a = 0 → (24 : ℚ) ≤ c2) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> norm_cast <;> omega
      obtain ⟨q1, q2, q3, q4⟩ := f2
      rcases g1 with ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ <;> push_cast at hX hc2
      · have := q4 rfl; linarith
      · have := q3 rfl; linarith
      · have := q2 rfl; linarith
      · linarith
  · rcases (by omega : a' = 0 ∨ a' = 1 ∨ 2 ≤ a') with rfl | rfl | h3
    · have h4 := sh.three0 rfl rfl
      rw [e3] at h4
      have f2 : (24 : ℚ) ≤ c2 ∧ (a = 1 → (26 : ℚ) ≤ c2) ∧ (a = 0 → (28 : ℚ) ≤ c2) := by
        refine ⟨?_, ?_, ?_⟩ <;> intros <;> norm_cast <;> omega
      obtain ⟨q1, q2, q3⟩ := f2
      rcases g1 with ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ <;> push_cast at hX hc2 h4
      · have := q3 rfl; linarith
      · have := q2 rfl; linarith
      · linarith
      · linarith
    · have h4 := sh.three rfl le_rfl
      have f2 : (20 : ℚ) ≤ c2 ∧ (a = 2 → (24 : ℚ) ≤ c2) ∧ (a = 1 → (24 : ℚ) ≤ c2) ∧
          (a = 0 → (26 : ℚ) ≤ c2) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> norm_cast <;> omega
      obtain ⟨q1, q2, q3, q4⟩ := f2
      rcases g1 with ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ <;> push_cast at hX hc2 h4
      · have := q4 rfl; linarith
      · have := q3 rfl; linarith
      · have := q2 rfl; linarith
      · linarith
    · have h4 := sh.three5 rfl rfl h3
      push_cast at h4
      exact big (by linarith)
  · rcases Nat.eq_zero_or_pos a' with rfl | h3
    · have h4 := sh.four0 rfl rfl
      rw [e4] at h4
      have f2 : (24 : ℚ) ≤ c2 ∧ (a = 1 → (26 : ℚ) ≤ c2) ∧ (a = 0 → (28 : ℚ) ≤ c2) := by
        refine ⟨?_, ?_, ?_⟩ <;> intros <;> norm_cast <;> omega
      obtain ⟨q1, q2, q3⟩ := f2
      rcases g1 with ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ <;> push_cast at hX hc2 h4
      · have := q3 rfl; linarith
      · have := q2 rfl; linarith
      · linarith
      · linarith
    · have h4 := sh.four le_rfl rfl h3
      push_cast at h4
      exact big (by linarith)
  · have h4 := sh.five h1
    push_cast at h4
    exact big (by linarith)

/-- `arith_two` for `n = 5`. -/
lemma arith_two5 {a o a' z o1 o2 c1 c2 : ℕ} {D T T' X x x' : ℚ} (hT : 0 ≤ T)
    (hT' : 0 ≤ T') (hD : 0 ≤ D) (hX : a + 3 / 4 * D ≤ X) (F1 : Facts 5 a o1 c1)
    (F2 : Facts 5 (a + a') o2 c2) (h1 : o1 + a = a + o + 2) (h2 : o2 + (a + a') = a + o + z)
    (ha' : a' ≤ z) (hz : 2 ≤ z) (hc1 : (c1 : ℚ) ≤ 2 * (D + (5 * 2 - T) + T'))
    (hc2 : (c2 : ℚ) ≤ 2 * (D + (5 * z - a' - T') + T)) (hx : (3 : ℚ) ≤ x)
    (sh : ShM 5 z a' T' x') (hs : 2 ≤ a + o) : (8 : ℚ) ≤ X + (x + x') := by
  have e3 : r3 5 = 1 / 9 := ite_eq_left rfl
  have e4 : r4 5 = 1 / 4 := ite_eq_left rfl
  have hx' := sh.ge hT' hz
  push_cast at hx'
  have b1 := F2.B1 rfl
  have b2 := F2.B2 rfl
  have b0 := F2.Z4
  have bX := F2.X
  by_cases ha : 2 ≤ a
  · have : (2 : ℚ) ≤ a := by exact_mod_cast ha
    linarith
  by_cases hl : z = 2 ∧ a' = 0
  · obtain ⟨rfl, rfl⟩ := hl
    push_cast at hc2
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · have f1 : (28 : ℚ) ≤ c1 := by
        have := F1.Z4 rfl (by omega); norm_cast; omega
      have f2 : (28 : ℚ) ≤ c2 := by norm_cast; omega
      push_cast at hX; linarith
    · have f1 : (24 : ℚ) ≤ c1 := by
        have := F1.W le_rfl (by omega); norm_cast; omega
      have f2 : (24 : ℚ) ≤ c2 := by
        have := F2.W le_rfl (by omega); norm_cast; omega
      push_cast at hX; linarith
  have hx' := sh.full hT' hz hl
  push_cast at hx'
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  swap
  · push_cast at hX; linarith
  have f1 : (28 : ℚ) ≤ c1 := by
    have := F1.Z4 rfl (by omega); norm_cast; omega
  push_cast at hX
  have big : (4 : ℚ) + 2 * T' / 5 ≤ x' → (8 : ℚ) ≤ X + (x + x') := fun h => by linarith
  rcases (by omega : z = 2 ∨ z = 3 ∨ z = 4 ∨ 5 ≤ z) with rfl | rfl | rfl | h3
  · have f2 : (21 : ℚ) ≤ c2 := by norm_cast; omega
    have h4 : (1 : ℚ) ≤ a' := by exact_mod_cast (by omega : 1 ≤ a')
    push_cast at hc2; linarith
  · rcases (by omega : a' = 0 ∨ a' = 1 ∨ 2 ≤ a') with rfl | rfl | h3
    · have h4 := sh.three0 rfl rfl
      rw [e3] at h4
      have f2 : (28 : ℚ) ≤ c2 := by norm_cast; omega
      push_cast at hc2 h4; linarith
    · have h4 := sh.three rfl le_rfl
      have f2 : (26 : ℚ) ≤ c2 := by norm_cast; omega
      push_cast at hc2 h4; linarith
    · have h4 := sh.three5 rfl rfl h3
      push_cast at h4
      exact big (by linarith)
  · rcases Nat.eq_zero_or_pos a' with rfl | h3
    · have h4 := sh.four0 rfl rfl
      rw [e4] at h4
      push_cast at h4; linarith
    · have h4 := sh.four le_rfl rfl h3
      push_cast at h4
      exact big (by linarith)
  · have h4 := sh.five h3
    push_cast at h4
    exact big (by linarith)

/-! The three lemmas for all `n ≥ 5`. -/

lemma arith_odd' {n a o a' z o2 c1 c2 : ℕ} {D T X x : ℚ} (hn : 5 ≤ n) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hX : a + r1 n * D ≤ X) (F1 : Facts n a o c1) (F2 : Facts n (a + a') o2 c2)
    (h2 : o2 + (a + a') = a + o + z) (ha' : a' ≤ z) (hz : 2 ≤ z) (hc1 : (c1 : ℚ) ≤ 2 * (D + T))
    (hc2 : (c2 : ℚ) ≤ 2 * (D + (n * z - a' - T))) (sh : ShM n z a' T x) (hs : 3 ≤ a + o) :
    2 * ((n : ℚ) - 1) ≤ X + x := by
  by_cases h5 : n = 5
  · subst h5
    have e1 : r1 5 = 3 / 4 := ite_eq_left rfl
    rw [e1] at hX
    push_cast at hc2
    have := arith_odd5 hT hD hX F1 F2 h2 ha' hz hc1 hc2 sh hs
    push_cast; linarith
  · have e1 : r1 n = 4 / 5 := ite_eq_right h5
    rw [e1] at hX
    exact arith_odd (by omega) hT hD hX F1 F2 h2 ha' hz hc1 hc2 (sh.toN h5) hs

lemma arith_even' {n a o o2 c2 : ℕ} {D T X x : ℚ} (hn : 5 ≤ n) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hX : a + r1 n * D ≤ X) (F2 : Facts n a o2 c2) (h2 : o2 + a = a + o + 2)
    (hc2 : (c2 : ℚ) ≤ 2 * (D + (n * 2 - T))) (hx : (n : ℚ) - 2 ≤ x) (hs : 2 ≤ a + o) :
    (n : ℚ) - 1 ≤ X + x := by
  by_cases h5 : n = 5
  · subst h5
    have e1 : r1 5 = 3 / 4 := ite_eq_left rfl
    rw [e1] at hX
    push_cast at hc2 hx ⊢
    rcases Nat.eq_zero_or_pos a with rfl | h3
    · have f2 : (28 : ℚ) ≤ c2 := by
        have := F2.Z4 rfl (by omega); norm_cast; omega
      push_cast at hX; linarith
    · have h3 : (1 : ℚ) ≤ a := by exact_mod_cast h3
      linarith
  · have e1 : r1 n = 4 / 5 := ite_eq_right h5
    rw [e1] at hX
    exact arith_even (by omega) hT hD hX F2 h2 hc2 hx hs

lemma arith_two' {n a o a' z o1 o2 c1 c2 : ℕ} {D T T' X x x' : ℚ} (hn : 5 ≤ n) (hT : 0 ≤ T)
    (hT' : 0 ≤ T') (hD : 0 ≤ D) (hX : a + r1 n * D ≤ X) (F1 : Facts n a o1 c1)
    (F2 : Facts n (a + a') o2 c2) (h1 : o1 + a = a + o + 2) (h2 : o2 + (a + a') = a + o + z)
    (ha' : a' ≤ z) (hz : 2 ≤ z) (hc1 : (c1 : ℚ) ≤ 2 * (D + (n * 2 - T) + T'))
    (hc2 : (c2 : ℚ) ≤ 2 * (D + (n * z - a' - T') + T)) (hx : (n : ℚ) - 2 ≤ x)
    (sh : ShM n z a' T' x') (hs : 2 ≤ a + o) : 2 * ((n : ℚ) - 1) ≤ X + (x + x') := by
  by_cases h5 : n = 5
  · subst h5
    have e1 : r1 5 = 3 / 4 := ite_eq_left rfl
    rw [e1] at hX
    push_cast at hc1 hc2 hx
    norm_num at hx
    have := arith_two5 hT hT' hD hX F1 F2 h1 h2 ha' hz hc1 hc2 hx sh hs
    push_cast; linarith
  · have e1 : r1 n = 4 / 5 := ite_eq_right h5
    rw [e1] at hX
    exact arith_two (by omega) hT hT' hD hX F1 F2 h1 h2 ha' hz hc1 hc2 hx (sh.toN h5) hs

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

section
variable (E : Dbl σ w τ π κ kT) (S : SysB σ w n u) (N : Normal τ)
include E S

lemma av_parts (Q : Finset N.P) : av π w (univ.filter fun x => N.π x ∈ Q) = ∑ Y ∈ Q, ap N π w Y := by
  rw [av, card_eq_sum_card_fiberwise (f := N.π) (t := Q) fun x hx => by
    simpa using (mem_filter.1 (mem_filter.1 hx).1).2]
  refine sum_congr rfl fun Y hY => ?_
  rw [ap, av]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => ⟨h.2, h.1.2⟩
  · rintro ⟨rfl, h⟩; exact ⟨⟨hY, h⟩, rfl⟩

lemma av_ov (Q : Finset N.P) : ov π w (univ.filter fun x => N.π x ∈ Q) +
    av π w (univ.filter fun x => N.π x ∈ Q) = ∑ Y ∈ Q, sz N Y := by
  have h1 : (univ.filter fun x => N.π x ∈ Q).card = ∑ Y ∈ Q, sz N Y := by
    rw [card_eq_sum_card_fiberwise (f := N.π) (t := Q) fun x hx => by
      simpa using (mem_filter.1 hx).2]
    refine sum_congr rfl fun Y hY => ?_
    rw [sz]
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨hY, rfl⟩
  rw [← h1, ov, av, ← card_filter_add_card_filter_not (s := univ.filter fun x => N.π x ∈ Q) (fun x => w (π x) = 1)]
  congr 2
  refine filter_congr fun x _ => ?_
  rcases S.w12 (π x) with h | h <;> simp [h]

end

section
variable (E : Dbl σ w τ π κ kT) (S : SysD σ w n u) (N : Normal τ)
include E S

/-- The cut around some parts of a block. -/
lemma cuts {B Q R : Finset N.P} (h : Q ∪ R = B) : ∃ c o : ℕ, o + ∑ Y ∈ Q, ap N π w Y = ∑ Y ∈ Q, sz N Y ∧
    Facts n (∑ Y ∈ Q, ap N π w Y) o c ∧
    (c : ℚ) ≤ 2 * (∑ Y ∈ Q, (n * sz N Y - ap N π w Y - cT N B Y / u : ℚ) + ∑ Y ∈ R, (cT N B Y / u : ℚ)) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  obtain ⟨c, h1, h2⟩ := cut_cover E S (univ.filter fun x => N.π x ∈ Q)
  refine ⟨c, _, by rw [← av_parts E S.toSysB N]; exact av_ov E S.toSysB N Q, av_parts E S.toSysB N Q ▸ h1, ?_⟩
  have h3 := cutZ N h
  have h4 : cC N B Q + ∑ Y ∈ Q, cT N B Y = ∑ Y ∈ Q, ∑ t, ct N Y t := by
    simp only [cC, cT]
    rw [sum_comm (s := Q), sum_comm (s := Q), ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [zero_add]
    · rw [sum_const_zero, add_zero]
  have h5 : (cC N B Q : ℚ) = ∑ Y ∈ Q, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
    rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h4
  have h6 : ∑ Y ∈ Q, (n * sz N Y - ap N π w Y - cT N B Y / u : ℚ) = cC N B Q / u := by
    rw [h5, sum_div]
    refine sum_congr rfl fun Y _ => ?_
    rw [← (part_D E S.toSysB N Y).2.1, sub_div]
  rw [h6, ← sum_div, ← add_div, ← mul_div_assoc, le_div_iff₀ hu]
  have h7 : u * c ≤ 2 * (cC N B Q + ∑ Y ∈ R, cT N B Y) := h2.trans (Nat.mul_le_mul_left 2 h3)
  have h8 : (u * c : ℚ) ≤ 2 * (cC N B Q + ∑ Y ∈ R, (cT N B Y : ℚ)) := by exact_mod_cast h7
  linarith

/-- **The blocks are paid.** -/
lemma pay_D {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShD N π w n u B Y (x Y)) :
    (n - 1 : ℚ) * (B.card - wt B.card) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨P, O, hPO, hdis, hP, hO⟩ := split_parts' N B
  have hPB : P ⊆ B := hPO ▸ subset_union_left
  have hOB : O ⊆ B := hPO ▸ subset_union_right
  have hcard : P.card + O.card = B.card := by rw [← hPO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ P, x Y + ∑ Y ∈ O, x Y := by rw [← hPO, sum_union hdis]
  have hn6 := S.hn
  have hn : (5 : ℚ) ≤ n := by exact_mod_cast S.hn
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
      unfold wt; omega
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y / u := fun Y => by positivity
  have hz : ∀ Y ∈ O, 2 ≤ sz N Y := fun Y hY => by have := hO Y hY; have := sz_pos N Y; omega
  have hsh : ∀ Y ∈ O, ShM n (sz N Y) (ap N π w Y) (cT N B Y / u) (x Y) := fun Y hY => by
    have h := hx Y (hOB hY)
    exact ⟨h.light, h.two, h.three0, h.three, h.three5, h.four0, h.four, h.five⟩
  -- the single vertices
  have hs : ∑ Y ∈ P, sz N Y = P.card := by rw [card_eq_sum_ones]; exact sum_congr rfl hP
  set D : ℚ := ∑ Y ∈ P, (n * sz N Y - ap N π w Y - cT N B Y / u : ℚ) with hD
  have hD0 : 0 ≤ D := sum_nonneg fun Y _ => sub_nonneg.2 (cT_le E S.toSysB N B Y)
  have hX : ((∑ Y ∈ P, ap N π w Y : ℕ) : ℚ) + r1 n * D ≤ ∑ Y ∈ P, x Y := by
    rw [hD, mul_sum, Nat.cast_sum, ← sum_add_distrib]
    exact sum_le_sum fun Y hY => (hx Y (hPB hY)).one (hP Y hY)
  have hr : (3 / 4 : ℚ) ≤ r1 n := by unfold r1; split_ifs <;> norm_num
  have hX1 : ((∑ Y ∈ P, ap N π w Y : ℕ) : ℚ) + 3 / 4 * D ≤ ∑ Y ∈ P, x Y :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hr hD0) _) hX
  have hX0 : 0 ≤ ∑ Y ∈ P, x Y := le_trans (by positivity) hX1
  rw [hsum]
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2 ∨ 3 ≤ O.card) with h0 | h0 | h0 | h0
  · -- only single vertices
    obtain rfl := card_eq_zero.1 h0
    obtain ⟨c, o, h1, F, h2⟩ := cuts E S N hPO
    rw [sum_empty, add_zero] at h2 ⊢
    rw [hs] at h1
    rw [← hD] at h2
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · have f : (10 * n : ℚ) ≤ 2 * c + 5 * (∑ Y ∈ P, ap N π w Y : ℕ) + 11 := by
        exact_mod_cast F.A3 (by omega)
      linarith
    · have f : (10 * n : ℚ) ≤ 2 * c + 5 * (∑ Y ∈ P, ap N π w Y : ℕ) + 6 := by
        exact_mod_cast F.F4 (by omega)
      by_cases h5 : n = 5
      · have : (n : ℚ) = 5 := by exact_mod_cast h5
        rw [this] at f ⊢
        linarith
      · rw [show r1 n = 4 / 5 from ite_eq_right h5] at hX
        linarith
  · -- one other part
    obtain ⟨Y, rfl⟩ := card_eq_one.1 h0
    have hYP : Y ∉ P := fun h => disjoint_left.1 hdis h (mem_singleton_self _)
    have hY := mem_singleton_self Y
    obtain ⟨c1, o1, h1, F1, h2⟩ := cuts E S N hPO
    obtain ⟨c2, o2, h3, F2, h4⟩ := cuts E S N (B := B) (Q := insert Y P) (R := ∅) (by
      rw [union_empty, ← hPO, union_comm, insert_eq])
    rw [sum_insert hYP, sum_insert hYP, hs] at h3
    rw [sum_insert hYP, add_comm] at F2
    rw [sum_insert hYP, ← hD, sum_empty, add_zero] at h4
    rw [hs] at h1
    rw [← hD, sum_singleton] at h2
    rw [sum_singleton]
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · by_cases hl : sz N Y = 2 ∧ ap N π w Y = 0
      · rw [hl.1, hl.2] at h4 h3
        rw [hl.2, add_zero] at F2
        push_cast at h4
        have := arith_even' (o := o1) hn6 (hT0 Y) hD0 hX F2 (by omega) (by linarith)
          ((hsh Y hY).light hl.1 hl.2) (by omega)
        linarith
      · have := (hsh Y hY).full (hT0 Y) (hz Y hY) hl
        linarith
    · have := arith_odd' hn6 (hT0 Y) hD0 hX F1 F2 (by omega) (ap_le N Y) (hz Y hY) h2 (by linarith)
        (hsh Y hY) (by omega)
      linarith
  · -- two other parts
    obtain ⟨Y, Z, hne, rfl⟩ := card_eq_two.1 h0
    have key : ∀ Y Z, Y ≠ Z → P ∪ {Y, Z} = B → Y ∉ P → Z ∉ P → Y ∈ ({Y, Z} : Finset N.P) →
        2 ≤ sz N Y → 2 ≤ sz N Z → ShM n (sz N Y) (ap N π w Y) (cT N B Y / u) (x Y) →
        ShM n (sz N Z) (ap N π w Z) (cT N B Z / u) (x Z) → 2 ≤ P.card →
        sz N Y = 2 → ap N π w Y = 0 → 2 * ((n : ℚ) - 1) ≤ ∑ Y ∈ P, x Y + (x Y + x Z) := by
      intro Y Z hne hPO hYP hZP _ hzY hzZ shY shZ hP2 k1 k2
      have e1 : insert Y P ∪ {Z} = B := by rw [← hPO]; ext W; simp
      have e2 : insert Z P ∪ {Y} = B := by rw [← hPO]; ext W; simp; tauto
      obtain ⟨c1, o1, h1, F1, h2⟩ := cuts E S N e1
      obtain ⟨c2, o2, h3, F2, h4⟩ := cuts E S N e2
      rw [sum_insert hYP, sum_insert hYP, hs, k1, k2, zero_add] at h1
      rw [sum_insert hYP, k2, zero_add] at F1
      rw [sum_insert hYP, ← hD, sum_singleton, k1, k2] at h2
      rw [sum_insert hZP, sum_insert hZP, hs] at h3
      rw [sum_insert hZP, add_comm] at F2
      rw [sum_insert hZP, ← hD, sum_singleton] at h4
      push_cast at h2
      have h5 : ∑ Y ∈ P, ap N π w Y ≤ P.card := hs ▸ sum_le_sum fun Y _ => ap_le N Y
      obtain ⟨o, ho⟩ := Nat.exists_eq_add_of_le h5
      exact arith_two' (o := o) hn6 (hT0 Y) (hT0 Z) hD0 hX F1 F2 (by omega) (by omega) (ap_le N Z) hzZ
        (by linarith) (by linarith) (shY.light k1 k2) shZ (by omega)
    have hY : Y ∈ ({Y, Z} : Finset N.P) := by simp
    have hZ : Z ∈ ({Y, Z} : Finset N.P) := by simp
    have g1 := (hsh Y hY).ge (hT0 Y) (hz Y hY)
    have g2 := (hsh Z hZ).ge (hT0 Z) (hz Z hZ)
    have hYP : Y ∉ P := fun h => disjoint_left.1 hdis h hY
    have hZP : Z ∉ P := fun h => disjoint_left.1 hdis h hZ
    rw [sum_pair hne]
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    rw [mul_comm]
    by_cases hl : sz N Y = 2 ∧ ap N π w Y = 0
    · exact key Y Z hne hPO hYP hZP hY (hz Y hY) (hz Z hZ) (hsh Y hY) (hsh Z hZ) (by omega) hl.1 hl.2
    by_cases hl' : sz N Z = 2 ∧ ap N π w Z = 0
    · rw [add_comm (x Y)]
      exact key Z Y hne.symm (by rw [pair_comm]; exact hPO) hZP hYP (by simp) (hz Z hZ) (hz Y hY)
        (hsh Z hZ) (hsh Y hY) (by omega) hl'.1 hl'.2
    have := (hsh Y hY).full (hT0 Y) (hz Y hY) hl
    have := (hsh Z hZ).full (hT0 Z) (hz Z hZ) hl'
    linarith
  · have h1 : (n - 2 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun Y hY => (hsh Y hY).ge (hT0 Y) (hz Y hY)
    have h2 : (3 : ℚ) ≤ O.card := by exact_mod_cast h0
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith

include N in
lemma no_normalD : False := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  have hn : (5 : ℚ) ≤ n := by exact_mod_cast S.hn
  choose x hx using fun Y => exists_shareD E N S Y
  have h1 : ∑ Y : N.P, gD N π w n u Y ≤
      (n - 1) * Fintype.card V' - 2 * (n - 1) * Fintype.card N.P + 2 * n := by
    have e1 : ∑ Y : N.P, gD N π w n u Y = (n - 1) * ∑ Y : N.P, (sz N Y : ℚ) -
        2 * (n - 1) * Fintype.card N.P + ∑ Y : N.P, (ap N π w Y : ℚ) +
        ((∑ Y : N.P, (cL N Y : ℚ)) / u - (∑ Y : N.P, (cQ N Y : ℚ)) / u) := by
      simp only [gD, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le (E.card3 S.card3) N
    have e2' := div_le_div_of_nonneg_right e2 hu.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V' := by exact_mod_cast sum_sz N
    have e4 : (∑ Y : N.P, (ap N π w Y : ℚ)) = 2 * n := by
      have : ∑ Y : N.P, ap N π w Y = 2 * n := by
        rw [← card_ge E S.toSysB, ← av_parts E S.toSysB N, av]
        congr 1; ext x; simp
      exact_mod_cast this
    rw [e1, e3, e4]; linarith
  have h2 : (Fintype.card V' : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V' + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gD N π w n u Y + (n - 1) * ∑ B ∈ big N, (B.card : ℚ) := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B =
        ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (((big N).filter fun B => Y ∈ B).card : ℚ) := by
      have : ∑ B ∈ big N, B.card = ∑ Y : N.P, ((big N).filter fun B => Y ∈ B).card := by
        simp only [card_eq_sum_ones]
        refine sum_comm' fun B Y => ?_
        simp only [mem_filter, mem_univ, and_true]
      exact_mod_cast this
    rw [e1, e2, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  have h4 : (n - 1) * ∑ B ∈ big N, (B.card : ℚ) - (n - 1) * ∑ B ∈ big N, (wt B.card : ℚ) ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay_D E S N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [← mul_sum, sum_sub_distrib]; ring
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ n - 1 by linarith)
  linarith

omit S in
/-- **The tree on the double cover.** -/
theorem exists_forest (S : SysD σ w n u) (hodd : Odd (Fintype.card V')) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V' :=
  (forest_or_normal Graphic.graphicParity τ (E.card3 S.card3) hodd).resolve_right
    fun ⟨N⟩ => no_normalD E S N

end

end EvenSmall
