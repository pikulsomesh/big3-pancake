import Mathlib.Tactic

/-! The inequalities of the count for degree 8 when `D ∩ aDa` has odd order. -/

namespace EvenEight

/-- lower bound for the cut around a set of points with `s` points -/
def C5 (s : ℕ) : ℕ := [0, 4, 7, 9, 11, 12].getD (min s 5) 0

/-- What a part with `z ≥ 2` vertices, `a` of them pairs, gives to a block with `T` of its units. -/
def Gift (z a : ℕ) (T x : ℚ) : Prop :=
  (z = 2 ∧ a = 0 ∧ 3 - T / 6 ≤ x ∧ 2 ≤ x) ∨ (2 ≤ z ∧ z + a = 3 ∧ 3 ≤ x ∧ T / 2 ≤ x) ∨
  (z = 4 ∧ a = 0 ∧ 3 + T / 4 ≤ x ∧ 1 + T / 2 ≤ x) ∨
  (2 ≤ z ∧ z + a = 4 ∧ 1 ≤ a ∧ 3 + T / 6 ≤ x ∧ 1 + T / 2 ≤ x) ∨
  (2 ≤ z ∧ z + a = 5 ∧ 3 + T / 4 ≤ x ∧ 2 + T / 2 ≤ x) ∨ (6 ≤ z + a ∧ 3 + T / 2 ≤ x)

lemma Gift.two {z a : ℕ} {T x : ℚ} (h : Gift z a T x) (hT : 0 ≤ T) :
    2 ≤ x ∧ (¬ (z = 2 ∧ a = 0) → 3 ≤ x) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, h3⟩
  · exact ⟨h4, fun h => absurd ⟨h1, h2⟩ h⟩
  all_goals exact ⟨by linarith, fun _ => by linarith⟩

lemma C5_ge {s : ℕ} : (2 ≤ s → (7 : ℚ) ≤ C5 s) ∧ (3 ≤ s → (9 : ℚ) ≤ C5 s) ∧ (4 ≤ s → (11 : ℚ) ≤ C5 s) ∧
    (5 ≤ s → (12 : ℚ) ≤ C5 s) := by
  rcases (by omega : s < 5 ∨ 5 ≤ s) with h | h
  · interval_cases s <;> norm_num [C5]
  · have : C5 s = 12 := by rw [C5, Nat.min_eq_right h]; rfl
    rw [this]; norm_num

/-- The gift of `a` single pairs and `x` other single vertices, with `T2` and `T1` units in the block. -/
def sg (a x : ℕ) (T1 T2 : ℚ) : ℚ := 2 / 3 * (4 * x - T1) + (3 * a - T2 / 6)

variable {a x : ℕ} {T1 T2 T T' X y y' : ℚ}

/-- No other part. -/
lemma payO0 (h1 : 0 ≤ T1) (h2 : 0 ≤ T2) (h1' : T1 ≤ 4 * x) (h2' : T2 ≤ 6 * a) (hX : sg a x T1 T2 ≤ X)
    (hs : 3 ≤ a + x)
    (cA : a ≤ 2 → (C5 (x + 2 * a) : ℚ) ≤ a + (4 * x + 6 * a - 2 * T1 - 2 * T2) + (T1 + T2))
    (cX : (C5 x : ℚ) ≤ 4 * x - 2 * T1 + (T1 + T2)) : 3 ≤ X ∧ (4 ≤ a + x → 6 ≤ X) := by
  unfold sg at hX
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | h
  · have cA := cA (by norm_num)
    refine ⟨?_, fun h => ?_⟩
    · have := (C5_ge.2.1 (by omega)).trans cA
      push_cast at *; linarith
    · have := (C5_ge.2.2.1 (by omega)).trans cA
      push_cast at *; linarith
  · have cA := cA (by norm_num)
    have c1 := (C5_ge.2.2.1 (by omega)).trans cA
    refine ⟨by push_cast at *; linarith, fun h => ?_⟩
    have := (C5_ge.2.2.2 (by omega)).trans cA
    push_cast at *; linarith
  · have cA := cA (by norm_num)
    refine ⟨by push_cast at *; linarith, fun h => ?_⟩
    have := (C5_ge.2.2.2 (by omega)).trans cA
    have := (C5_ge.1 (by omega)).trans cX
    push_cast at *; linarith
  · have : (3 : ℚ) ≤ a := by exact_mod_cast h
    exact ⟨by linarith, fun _ => by linarith⟩

/-- One other part. -/
lemma payO1 {z k : ℕ} (h1 : 0 ≤ T1) (h2 : 0 ≤ T2) (h1' : T1 ≤ 4 * x) (h2' : T2 ≤ 6 * a)
    (hX : sg a x T1 T2 ≤ X) (hT : 0 ≤ T) (hT' : T ≤ 4 * z + 2 * k) (hkz : k ≤ z) (g : Gift z k T y)
    (cA : a ≤ 2 → (C5 (x + 2 * a) : ℚ) ≤ a + (4 * x + 6 * a - 2 * T1 - 2 * T2) + (T1 + T2 + T))
    (cX : (C5 x : ℚ) ≤ 4 * x - 2 * T1 + (T1 + T2 + T))
    (cAY : a + k ≤ 2 → (C5 (x + 2 * a + (z + k)) : ℚ) ≤
      a + k + (4 * x + 6 * a - 2 * T1 - 2 * T2 + (4 * z + 2 * k - 2 * T)) + (T1 + T2 + T))
    (cXY : k ≤ 2 → (C5 (x + (z + k)) : ℚ) ≤
      k + (4 * x - 2 * T1 + (4 * z + 2 * k - 2 * T)) + (T1 + T2 + T)) :
    (2 ≤ a + x → 3 ≤ X + y) ∧ (3 ≤ a + x → 6 ≤ X + y) := by
  have g2 := g.two hT
  unfold sg at hX
  have hX0 : 0 ≤ X := by
    have : (0 : ℚ) ≤ a := by positivity
    linarith
  have hA := fun h : a ≤ 2 => cA h
  have hAY := fun (h : a + k ≤ 2) (h' : 5 ≤ x + 2 * a + (z + k)) => (C5_ge.2.2.2 h').trans (cAY h)
  have hAY' := fun (h : a + k ≤ 2) (h' : 4 ≤ x + 2 * a + (z + k)) => (C5_ge.2.2.1 h').trans (cAY h)
  have hXY := fun (h : k ≤ 2) (h' : 5 ≤ x + (z + k)) => (C5_ge.2.2.2 h').trans (cXY h)
  clear cA cAY cXY
  rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | h
  · have hT2 : T2 = 0 := by push_cast at h2'; linarith
    subst hT2
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rcases g with ⟨rfl, rfl, h3, h4⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, -, h3, -⟩ | ⟨-, -, h3, -⟩ |
        ⟨-, h3⟩
      · have := hAY' (by omega) (by omega)
        push_cast at *
        linarith
      all_goals linarith
    · have hA := (C5_ge.2.1 (by omega)).trans (hA (by omega))
      rcases g with ⟨rfl, rfl, h3, h4⟩ | ⟨h5, h6, h3, h4⟩ | ⟨rfl, rfl, h3, h4⟩ | ⟨h5, h6, h7, h3, h4⟩ |
        ⟨h5, h6, h3, h4⟩ | ⟨-, h3⟩
      · have := hAY (by omega) (by omega)
        push_cast at *; linarith
      · rcases (by omega : z = 2 ∧ k = 1 ∨ z = 3 ∧ k = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · have := hAY (by omega) (by omega)
          push_cast at *; linarith
      · have := hAY (by omega) (by omega)
        push_cast at *; linarith
      · rcases (by omega : z = 2 ∧ k = 2 ∨ z = 3 ∧ k = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · have := hAY (by omega) (by omega)
          push_cast at *; linarith
      · have hz : (z : ℚ) + k = 5 := by exact_mod_cast h6
        have hk : (k : ℚ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
        push_cast at *
        rcases le_total T 9 with h | h <;> linarith
      · push_cast at *
        rcases le_total T 9 with h | h <;> linarith
  · refine ⟨fun hs => by push_cast at *; linarith [g2.1], fun hs => ?_⟩
    have hA := (C5_ge.2.2.1 (by omega)).trans (hA (by omega))
    have hX7 := (C5_ge.1 (by omega)).trans cX
    rcases g with ⟨rfl, rfl, h3, h4⟩ | ⟨h5, h6, h3, h4⟩ | ⟨rfl, rfl, h3, h4⟩ | ⟨h5, h6, h7, h3, h4⟩ |
      ⟨h5, h6, h3, h4⟩ | ⟨-, h3⟩
    · have := hAY (by omega) (by omega)
      push_cast at *; linarith
    · have hXY := hXY (by omega) (by omega)
      rcases (by omega : z = 2 ∧ k = 1 ∨ z = 3 ∧ k = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · have := hAY (by omega) (by omega)
        push_cast at *; linarith
    all_goals push_cast at *
    all_goals rcases le_total T 6 with h | h <;> linarith
  · have h' : (2 : ℚ) ≤ a := by exact_mod_cast h
    refine ⟨fun _ => by linarith [g2.1], fun _ => ?_⟩
    rcases g with ⟨rfl, rfl, h3, h4⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, -, h3, -⟩ | ⟨-, -, h3, -⟩ |
      ⟨-, h3⟩
    all_goals linarith

/-- Two other parts, one of them with two vertices and no pair. -/
lemma payO2 {z k : ℕ} (h1 : 0 ≤ T1) (h2 : 0 ≤ T2) (h1' : T1 ≤ 4 * x) (h2' : T2 ≤ 6 * a)
    (hX : sg a x T1 T2 ≤ X) (hT : 0 ≤ T) (hT8 : T ≤ 8) (hT' : 0 ≤ T') (g : Gift 2 0 T y) (g' : Gift z k T' y')
    (cY : a ≤ 2 → (C5 (x + 2 * a + 2) : ℚ) ≤
      a + (4 * x + 6 * a - 2 * T1 - 2 * T2 + (8 - 2 * T)) + (T1 + T2 + T + T'))
    (cZ : a + k ≤ 2 → (C5 (x + 2 * a + (z + k)) : ℚ) ≤
      a + k + (4 * x + 6 * a - 2 * T1 - 2 * T2 + (4 * z + 2 * k - 2 * T')) + (T1 + T2 + T + T'))
    (hs : 2 ≤ a + x) : 6 ≤ X + (y + y') := by
  have g1 : 3 - T / 6 ≤ y ∧ 2 ≤ y := by
    rcases g with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    all_goals omega
  have g2 := g'.two hT'
  unfold sg at hX
  rcases Nat.eq_zero_or_pos a with rfl | h
  swap
  · have : (1 : ℚ) ≤ a := by exact_mod_cast h
    linarith [g1.2, g2.1]
  have c1 := (C5_ge.2.2.1 (by omega)).trans (cY (by omega))
  have c2 := fun (h : 0 + k ≤ 2) (h' : 5 ≤ x + 2 * 0 + (z + k)) => (C5_ge.2.2.2 h').trans (cZ h)
  have c3 := fun (h : 0 + k ≤ 2) (h' : 4 ≤ x + 2 * 0 + (z + k)) => (C5_ge.2.2.1 h').trans (cZ h)
  clear cY cZ
  rcases g' with ⟨rfl, rfl, h5, h6⟩ | ⟨h5, h6, h7, h8⟩ | ⟨rfl, rfl, h7, h8⟩ | ⟨h5, h6, h9, h7, h8⟩ |
    ⟨h5, h6, h7, h8⟩ | ⟨-, h7⟩
  · have := c3 (by omega) (by omega)
    push_cast at *; linarith
  · rcases (by omega : z = 2 ∧ k = 1 ∨ z = 3 ∧ k = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · have := c2 (by omega) (by omega)
      push_cast at *; linarith
  · have := c2 (by omega) (by omega)
    push_cast at *; linarith
  · rcases (by omega : z = 2 ∧ k = 2 ∨ z = 3 ∧ k = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · have := c2 (by omega) (by omega)
      push_cast at *; linarith
  · push_cast at *; linarith
  · push_cast at *; linarith

end EvenEight
