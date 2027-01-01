import EvenEight.Cover

/-! The arithmetic of the count for degree 8. -/

namespace EvenEight

/-- What a part with `z ≥ 2` vertices, `a` of them over pairs, gives to a block with `T` of its units. -/
structure ShF (z a : ℕ) (T x : ℚ) : Prop where
  light : z = 2 → a = 0 → 3 - T / 6 ≤ x ∧ 2 ≤ x
  two : z = 2 → 1 ≤ a → 3 ≤ x
  three0 : z = 3 → a = 0 → 3 ≤ x
  three1 : z = 3 → a = 1 → 3 + T / 5 ≤ x
  three : z = 3 → 2 ≤ a → 3 + T / 2 ≤ x
  four0 : z = 4 → a = 0 → 3 + T / 4 ≤ x
  four1 : z = 4 → a = 1 → 3 + T / 3 ≤ x
  four : z = 4 → 2 ≤ a → 3 + T / 2 ≤ x
  five0 : z = 5 → a = 0 → 3 + T / 3 ≤ x
  five : z = 5 → 1 ≤ a → 3 + T / 2 ≤ x
  six : 6 ≤ z → 3 + T / 2 ≤ x

/-- The ten kinds of parts. -/
lemma ShF.cases {z a : ℕ} {T x : ℚ} (h : ShF z a T x) (hz : 2 ≤ z) :
    (z = 2 ∧ a = 0 ∧ 3 - T / 6 ≤ x ∧ 2 ≤ x) ∨ (z = 2 ∧ 1 ≤ a ∧ 3 ≤ x) ∨ (z = 3 ∧ a = 0 ∧ 3 ≤ x) ∨
    (z = 3 ∧ a = 1 ∧ 3 + T / 5 ≤ x) ∨ (z = 4 ∧ a = 0 ∧ 3 + T / 4 ≤ x) ∨
    (z = 4 ∧ a = 1 ∧ 3 + T / 3 ≤ x) ∨ (z = 5 ∧ a = 0 ∧ 3 + T / 3 ≤ x) ∨ 3 + T / 2 ≤ x := by
  rcases (by omega : z = 2 ∧ a = 0 ∨ z = 2 ∧ 1 ≤ a ∨ z = 3 ∧ a = 0 ∨ z = 3 ∧ a = 1 ∨ z = 3 ∧ 2 ≤ a ∨
    z = 4 ∧ a = 0 ∨ z = 4 ∧ a = 1 ∨ z = 4 ∧ 2 ≤ a ∨ z = 5 ∧ a = 0 ∨ z = 5 ∧ 1 ≤ a ∨ 6 ≤ z) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · exact Or.inl ⟨h1, h2, h.light h1 h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h.two h1 h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h.three0 h1 h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h.three1 h1 h2⟩)))
  · have := h.three h1 h2; repeat right
    exact this
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h.four0 h1 h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h.four1 h1 h2⟩)))))
  · have := h.four h1 h2; repeat right
    exact this
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h.five0 h1 h2⟩))))))
  · have := h.five h1 h2; repeat right
    exact this
  · have := h.six h1; repeat right
    exact this

/-- Values of `T4`. -/
lemma T4_cases {a o c : ℕ} (h : T4 a o ≤ c) : ∃ i : ℕ, i ≤ 5 ∧ (o = i ∨ i = 5 ∧ 5 ≤ o) ∧ T4 a i ≤ c := by
  rw [T4_min] at h
  exact ⟨min o 5, by omega, by omega, h⟩

lemma T4_add {a o c i k : ℕ} (h : T4 a o ≤ c) (hi : o = i + k ∨ i = 5 ∧ 5 ≤ o) : T4 a (min (i + k) 5) ≤ c := by
  rcases hi with h1 | ⟨h1, h2⟩
  · rwa [← h1, ← T4_min]
  · rw [T4_min, show min o 5 = 5 by omega] at h
    rwa [show min (i + k) 5 = 5 by omega]

/-- No other part. -/
lemma pay0 {a o c : ℕ} {D X : ℚ} (hX : a + 2 / 3 * D ≤ X) (F : T4 a o ≤ c) (hc : (c : ℚ) ≤ 2 * D)
    (_ : 0 ≤ D) (hs : 3 ≤ a + o) : 3 ≤ X ∧ (4 ≤ a + o → 6 ≤ X) := by
  by_cases h6 : 6 ≤ a
  · have : (6 : ℚ) ≤ a := by exact_mod_cast h6
    exact ⟨by linarith, fun _ => by linarith⟩
  obtain ⟨i, hi, hi', hF⟩ := T4_cases F
  have h5 : a ≤ 5 := by omega
  clear F
  have hF' : ((T4 a i : ℕ) : ℚ) ≤ 2 * D := le_trans (by exact_mod_cast hF) hc
  clear hF
  constructor
  · interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX; linarith)
  · intro h4
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX; linarith)

/-- One other part, with two vertices and none over a pair. -/
lemma pay1_light {a o o2 c : ℕ} {D T X x : ℚ} (hX : a + 2 / 3 * D ≤ X) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (F : T4 a o2 ≤ c) (h2 : o2 = o + 2) (hc : (c : ℚ) ≤ 2 * (D + (4 * 2 - T))) (hx : 2 ≤ x)
    (hs : 2 ≤ a + o) : 3 ≤ X + x := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · obtain ⟨i, hi, hi', hF⟩ := T4_cases F
    have hF' : ((T4 0 i : ℕ) : ℚ) ≤ 2 * (D + (4 * 2 - T)) := le_trans (by exact_mod_cast hF) hc
    push_cast at hX
    interval_cases i <;> first | (exfalso; omega) | (norm_num [T4] at hF'; linarith)
  · have : (1 : ℚ) ≤ a := by exact_mod_cast h
    linarith

set_option maxHeartbeats 1600000 in
/-- One other part, block of even size. -/
lemma pay1 {a o a' z o2 c1 c2 : ℕ} {D T X x : ℚ} (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hX : a + 2 / 3 * D ≤ X) (F1 : T4 a o ≤ c1) (F2 : T4 (a + a') o2 ≤ c2)
    (h2 : o2 + a' = o + z) (ha' : a' ≤ z) (hz : 2 ≤ z) (hc1 : (c1 : ℚ) ≤ 2 * (D + T))
    (hc2 : (c2 : ℚ) ≤ 2 * (D + (4 * z - a' - T))) (sh : ShF z a' T x) (hs : 3 ≤ a + o) :
    6 ≤ X + x := by
  obtain ⟨i, hi, hi', hF⟩ := T4_cases F1
  have hF' : ((T4 a i : ℕ) : ℚ) ≤ 2 * (D + T) := le_trans (by exact_mod_cast hF) hc1
  have hc : ∀ k j, a' = j → o2 = o + k → ((T4 (a + j) (min (i + k) 5) : ℕ) : ℚ) ≤
      2 * (D + (4 * z - a' - T)) := by
    rintro k j rfl h
    exact le_trans (by exact_mod_cast T4_add (i := i) (k := k) F2 (by omega)) hc2
  clear F1 F2 hF hc1 hc2
  rcases Nat.lt_or_ge a 4 with h4 | h4
  swap
  · have : (4 : ℚ) ≤ a := by exact_mod_cast h4
    rcases sh.cases hz with ⟨-, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩ | ⟨-, -, h⟩ | h <;> linarith
  rcases sh.cases hz with ⟨rfl, rfl, h, -⟩ | ⟨rfl, h', h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
    ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | h
  · have h3 := hc 2 0 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · rcases (by omega : a' = 1 ∨ a' = 2) with rfl | rfl
    · have h3 := hc 1 1 rfl (by omega)
      clear hc
      interval_cases a <;> interval_cases i <;>
        first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
    · have h3 := hc 0 2 rfl (by omega)
      clear hc
      interval_cases a <;> interval_cases i <;>
        first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · have h3 := hc 3 0 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · have h3 := hc 2 1 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · have h3 := hc 4 0 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · have h3 := hc 3 1 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · have h3 := hc 5 0 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX; linarith)

set_option maxHeartbeats 1600000 in
/-- Two other parts, one of them with two vertices and none over a pair. -/
lemma pay2 {a o a' z o1 o2 c1 c2 : ℕ} {D T T' X x x' : ℚ} (hT : 0 ≤ T) (hT' : 0 ≤ T') (hD : 0 ≤ D)
    (hX : a + 2 / 3 * D ≤ X) (F1 : T4 a o1 ≤ c1) (F2 : T4 (a + a') o2 ≤ c2) (h1 : o1 = o + 2)
    (h2 : o2 + a' = o + z) (ha' : a' ≤ z) (hz : 2 ≤ z)
    (hc1 : (c1 : ℚ) ≤ 2 * (D + (4 * 2 - T) + T'))
    (hc2 : (c2 : ℚ) ≤ 2 * (D + (4 * z - a' - T') + T)) (hx : 3 - T / 6 ≤ x) (hx2 : 2 ≤ x)
    (sh : ShF z a' T' x') (hs : 2 ≤ a + o) : 6 ≤ X + (x + x') := by
  obtain ⟨i, hi, hi', -⟩ := T4_cases (le_refl (T4 0 o))
  have hF' : ((T4 a (min (i + 2) 5) : ℕ) : ℚ) ≤ 2 * (D + (4 * 2 - T) + T') :=
    le_trans (by exact_mod_cast T4_add (i := i) (k := 2) F1 (by omega)) hc1
  have hc : ∀ k j, a' = j → o2 = o + k → ((T4 (a + j) (min (i + k) 5) : ℕ) : ℚ) ≤
      2 * (D + (4 * z - a' - T') + T) := by
    rintro k j rfl h
    exact le_trans (by exact_mod_cast T4_add (i := i) (k := k) F2 (by omega)) hc2
  clear F1 F2 hc1 hc2
  rcases Nat.lt_or_ge a 2 with h4 | h4
  swap
  · have : (2 : ℚ) ≤ a := by exact_mod_cast h4
    rcases sh.cases hz with ⟨-, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩ | ⟨-, -, h⟩ | h <;> linarith
  rcases sh.cases hz with ⟨rfl, rfl, h, h'⟩ | ⟨rfl, h', h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
    ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | h
  · have h3 := hc 2 0 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · rcases (by omega : a' = 1 ∨ a' = 2) with rfl | rfl
    · have h3 := hc 1 1 rfl (by omega)
      clear hc
      interval_cases a <;> interval_cases i <;>
        first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
    · have h3 := hc 0 2 rfl (by omega)
      clear hc
      interval_cases a <;> interval_cases i <;>
        first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · have h3 := hc 3 0 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · have h3 := hc 2 1 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · have h3 := hc 4 0 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · have h3 := hc 3 1 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · have h3 := hc 5 0 rfl (by omega)
    clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX h3; linarith)
  · clear hc
    interval_cases a <;> interval_cases i <;>
      first | (exfalso; omega) | (norm_num [T4] at hF' hX; linarith)

end EvenEight
