import ReflMini.Sys

/-! The arithmetic for blocks whose single bags have few points. Here `s`, `p`, `c` are the numbers of single
points, pairs and bags `C`, `a` is the number of their points, `A` and `B` are the numbers of block lines at the single
points and at the pairs. -/

namespace ReflMini

set_option maxHeartbeats 8000000 in
lemma num0_25 {s p c a : ℕ} {m A B : ℚ} (hm : 25 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 15) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 0 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 1 * (p * (a + 0)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 3 ≤ s + p + c) :
    m ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 15 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 7 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 15 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

set_option maxHeartbeats 8000000 in
lemma num0_23 {s p c a : ℕ} {m A B : ℚ} (hm : 23 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 12) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 0 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 1 * (p * (a + 0)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 3 ≤ s + p + c) :
    m ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 12 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 6 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 12 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

/-- No other part. -/
lemma num0 {s p c a : ℕ} {m A B : ℚ} (hm : (25 ≤ m ∧ a ≤ 15) ∨ (23 ≤ m ∧ a ≤ 12)) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 0 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 1 * (p * (a + 0)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 3 ≤ s + p + c) :
    m ≤ (s + p) * m - A - 23 / 42 * B := by
  rcases hm with ⟨hm, ha⟩ | ⟨hm, ha⟩
  · exact num0_25 hm h0 hC hc ha h1 h2 hA hA' hB hT hb
  · exact num0_23 hm h0 hC hc ha h1 h2 hA hA' hB hT hb

set_option maxHeartbeats 8000000 in
lemma num0'_25 {s p c a : ℕ} {m A B : ℚ} (hm : 25 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 15) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 0 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 1 * (p * (a + 0)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 4 ≤ s + p + c) (he : (s + p + c) % 2 = 0) :
    2 * m ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 15 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 7 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 15 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

set_option maxHeartbeats 8000000 in
lemma num0'_23 {s p c a : ℕ} {m A B : ℚ} (hm : 23 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 12) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 0 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 1 * (p * (a + 0)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 4 ≤ s + p + c) (he : (s + p + c) % 2 = 0) :
    2 * m ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 12 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 6 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 12 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

/-- No other part, an even number of bags. -/
lemma num0' {s p c a : ℕ} {m A B : ℚ} (hm : (25 ≤ m ∧ a ≤ 15) ∨ (23 ≤ m ∧ a ≤ 12)) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 0 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 1 * (p * (a + 0)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 4 ≤ s + p + c) (he : (s + p + c) % 2 = 0) :
    2 * m ≤ (s + p) * m - A - 23 / 42 * B := by
  rcases hm with ⟨hm, ha⟩ | ⟨hm, ha⟩
  · exact num0'_25 hm h0 hC hc ha h1 h2 hA hA' hB hT hb he
  · exact num0'_23 hm h0 hC hc ha h1 h2 hA hA' hB hT hb he

set_option maxHeartbeats 8000000 in
lemma num1_25 {s p c a : ℕ} {m A B : ℚ} (hm : 25 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 15) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 2 * (s * (a + 0 - 1))) (hA' : A ≤ 2 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 2 * (p * (a + 0)))
    (hT : A + B ≤ 2 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 2 ≤ s + p + c) :
    9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 15 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 7 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 15 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

set_option maxHeartbeats 8000000 in
lemma num1_23 {s p c a : ℕ} {m A B : ℚ} (hm : 23 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 12) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 2 * (s * (a + 0 - 1))) (hA' : A ≤ 2 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 2 * (p * (a + 0)))
    (hT : A + B ≤ 2 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 2 ≤ s + p + c) :
    9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 12 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 6 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 12 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

/-- One other part. -/
lemma num1 {s p c a : ℕ} {m A B : ℚ} (hm : (25 ≤ m ∧ a ≤ 15) ∨ (23 ≤ m ∧ a ≤ 12)) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 2 * (s * (a + 0 - 1))) (hA' : A ≤ 2 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 2 * (p * (a + 0)))
    (hT : A + B ≤ 2 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 2 ≤ s + p + c) :
    9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  rcases hm with ⟨hm, ha⟩ | ⟨hm, ha⟩
  · exact num1_25 hm h0 hC hc ha h1 h2 hA hA' hB hT hb
  · exact num1_23 hm h0 hC hc ha h1 h2 hA hA' hB hT hb

set_option maxHeartbeats 8000000 in
lemma num1'_25 {s p c a : ℕ} {m A B : ℚ} (hm : 25 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 15) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 2 * (s * (a + 0 - 1))) (hA' : A ≤ 2 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 2 * (p * (a + 0)))
    (hT : A + B ≤ 2 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 3 ≤ s + p + c) (he : (s + p + c) % 2 = 1) :
    m + 9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 15 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 7 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 15 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

set_option maxHeartbeats 8000000 in
lemma num1'_23 {s p c a : ℕ} {m A B : ℚ} (hm : 23 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 12) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 2 * (s * (a + 0 - 1))) (hA' : A ≤ 2 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 2 * (p * (a + 0)))
    (hT : A + B ≤ 2 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 3 ≤ s + p + c) (he : (s + p + c) % 2 = 1) :
    m + 9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 12 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 6 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 12 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

/-- One other part, an odd number of single bags. -/
lemma num1' {s p c a : ℕ} {m A B : ℚ} (hm : (25 ≤ m ∧ a ≤ 15) ∨ (23 ≤ m ∧ a ≤ 12)) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 2 * (s * (a + 0 - 1))) (hA' : A ≤ 2 * (s * (s + 2 * p + 3 * c + 0 - 1)))
    (hB : B ≤ 2 * (p * (a + 0)))
    (hT : A + B ≤ 2 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 0))) (hb : 3 ≤ s + p + c) (he : (s + p + c) % 2 = 1) :
    m + 9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  rcases hm with ⟨hm, ha⟩ | ⟨hm, ha⟩
  · exact num1'_25 hm h0 hC hc ha h1 h2 hA hA' hB hT hb he
  · exact num1'_23 hm h0 hC hc ha h1 h2 hA hA' hB hT hb he

set_option maxHeartbeats 8000000 in
lemma num2_25 {s p c a : ℕ} {m A B : ℚ} (hm : 25 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 15) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 8 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 8 - 1)))
    (hB : B ≤ 1 * (p * (a + 8)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 4))) (hb : 2 ≤ s + p + c) :
    9 ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 15 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 7 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 15 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

set_option maxHeartbeats 8000000 in
lemma num2_23 {s p c a : ℕ} {m A B : ℚ} (hm : 23 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 12) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 8 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 8 - 1)))
    (hB : B ≤ 1 * (p * (a + 8)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 4))) (hb : 2 ≤ s + p + c) :
    9 ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 12 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 6 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 12 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

/-- Two other parts with two bags each, without `C`. -/
lemma num2 {s p c a : ℕ} {m A B : ℚ} (hm : (25 ≤ m ∧ a ≤ 15) ∨ (23 ≤ m ∧ a ≤ 12)) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 8 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 8 - 1)))
    (hB : B ≤ 1 * (p * (a + 8)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 4))) (hb : 2 ≤ s + p + c) :
    9 ≤ (s + p) * m - A - 23 / 42 * B := by
  rcases hm with ⟨hm, ha⟩ | ⟨hm, ha⟩
  · exact num2_25 hm h0 hC hc ha h1 h2 hA hA' hB hT hb
  · exact num2_23 hm h0 hC hc ha h1 h2 hA hA' hB hT hb

set_option maxHeartbeats 8000000 in
lemma num2'_25 {s p c a : ℕ} {m A B : ℚ} (hm : 25 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 0) (ha : a ≤ 15) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 10 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 10 - 1)))
    (hB : B ≤ 1 * (p * (a + 10)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 5))) (hb : 2 ≤ s + p + c) :
    9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 15 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 7 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 15 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

set_option maxHeartbeats 8000000 in
lemma num2'_23 {s p c a : ℕ} {m A B : ℚ} (hm : 23 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 0) (ha : a ≤ 12) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 10 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 10 - 1)))
    (hB : B ≤ 1 * (p * (a + 10)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 5))) (hb : 2 ≤ s + p + c) :
    9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 12 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 6 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 12 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

/-- Two other parts with two bags each, one with `C`. -/
lemma num2' {s p c a : ℕ} {m A B : ℚ} (hm : (25 ≤ m ∧ a ≤ 15) ∨ (23 ≤ m ∧ a ≤ 12)) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 0) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 1 * (s * (a + 10 - 1))) (hA' : A ≤ 1 * (s * (s + 2 * p + 3 * c + 10 - 1)))
    (hB : B ≤ 1 * (p * (a + 10)))
    (hT : A + B ≤ 1 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 5))) (hb : 2 ≤ s + p + c) :
    9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  rcases hm with ⟨hm, ha⟩ | ⟨hm, ha⟩
  · exact num2'_25 hm h0 hC hc ha h1 h2 hA hA' hB hT hb
  · exact num2'_23 hm h0 hC hc ha h1 h2 hA hA' hB hT hb

set_option maxHeartbeats 8000000 in
lemma num3_25 {s p c a : ℕ} {m A B : ℚ} (hm : 25 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 15) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 2 * (s * (a + 4 - 1))) (hA' : A ≤ 2 * (s * (s + 2 * p + 3 * c + 4 - 1)))
    (hB : B ≤ 2 * (p * (a + 4)))
    (hT : A + B ≤ 2 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 2))) (hb : 2 ≤ s + p + c) (he : (s + p + c) % 2 = 0) :
    9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 15 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 7 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 15 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

set_option maxHeartbeats 8000000 in
lemma num3_23 {s p c a : ℕ} {m A B : ℚ} (hm : 23 ≤ m) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (ha : a ≤ 12) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 2 * (s * (a + 4 - 1))) (hA' : A ≤ 2 * (s * (s + 2 * p + 3 * c + 4 - 1)))
    (hB : B ≤ 2 * (p * (a + 4)))
    (hT : A + B ≤ 2 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 2))) (hb : 2 ≤ s + p + c) (he : (s + p + c) % 2 = 0) :
    9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  have ha' : (a : ℚ) ≤ 12 := by exact_mod_cast ha
  have h2' : (a : ℚ) ≤ s + 2 * p + 4 * c := by exact_mod_cast h2
  have hp : p ≤ 6 := by omega
  generalize (a : ℚ) = x at *
  have hs : s ≤ 12 := by omega
  interval_cases c <;> interval_cases p <;> interval_cases s <;> first | omega | (
    norm_num at hA hA' hB hC hT h2' ⊢; linarith)

/-- Two other parts, one with two bags, without `C`. -/
lemma num3 {s p c a : ℕ} {m A B : ℚ} (hm : (25 ≤ m ∧ a ≤ 15) ∨ (23 ≤ m ∧ a ≤ 12)) (h0 : 0 ≤ B) (hC : A ≤ s * m) (hc : c ≤ 1) (h1 : s + 2 * p + 2 * c ≤ a)
    (h2 : a ≤ s + 2 * p + 4 * c) (hA : A ≤ 2 * (s * (a + 4 - 1))) (hA' : A ≤ 2 * (s * (s + 2 * p + 3 * c + 4 - 1)))
    (hB : B ≤ 2 * (p * (a + 4)))
    (hT : A + B ≤ 2 * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + 2))) (hb : 2 ≤ s + p + c) (he : (s + p + c) % 2 = 0) :
    9 / 2 ≤ (s + p) * m - A - 23 / 42 * B := by
  rcases hm with ⟨hm, ha⟩ | ⟨hm, ha⟩
  · exact num3_25 hm h0 hC hc ha h1 h2 hA hA' hB hT hb he
  · exact num3_23 hm h0 hC hc ha h1 h2 hA hA' hB hT hb he

end ReflMini
