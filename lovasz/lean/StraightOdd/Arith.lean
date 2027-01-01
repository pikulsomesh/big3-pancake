import StraightOdd.Rules

/-! The arithmetic of blocks with one or two parts of several vertices, for `n ≥ 9`
(`SHORT_ABAC.md`, section 6, in a simpler form: a single heavy vertex has loss 1). -/

namespace StraightOdd

set_option linter.unusedVariables false

/-- What is known about the single vertices of a block: `s` light and `p` heavy ones, `cl` and `ch`
triples outside, `δ` a bound for the weight of one of two other parts. -/
structure SD (n s p δ : ℕ) (cl ch P : ℚ) : Prop where
  l0 : 0 ≤ cl
  h0 : 0 ≤ ch
  al : (s : ℚ) * (n + 1 - (s + 2 * p) - δ) ≤ cl
  ah : 2 * (p : ℚ) * (n + 1 - (s + 2 * p) - δ) ≤ ch
  pay : cl + p + ch / 2 ≤ P

variable {n s p δ : ℕ} {cl ch P : ℚ}

lemma SD.ge (h : SD n s p δ cl ch P) : (p : ℚ) + (s + p) * (n + 1 - (s + 2 * p) - δ) ≤ P ∧
    p + (cl + ch) / 2 ≤ P ∧ (p : ℚ) ≤ P := by
  have h1 := h.l0; have h2 := h.h0; have h3 := h.al; have h4 := h.ah; have h5 := h.pay
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The pointwise bound with a fixed number of vertices. -/
lemma SD.pt (h : SD n s p δ cl ch P) {j b : ℕ} (hj : j ≤ s + p) (hb : s + 2 * p + b + δ ≤ n + 1) :
    (p : ℚ) + j * b ≤ P := by
  refine le_trans ?_ h.ge.1
  have h1 : (j : ℚ) ≤ s + p := by exact_mod_cast hj
  have h2 : ((s : ℚ) + 2 * p + b + δ) ≤ n + 1 := by exact_mod_cast hb
  have h3 : (b : ℚ) ≤ n + 1 - (s + 2 * p) - δ := by linarith
  have h4 : (0 : ℚ) ≤ b := by positivity
  have h5 : (0 : ℚ) ≤ j := by positivity
  nlinarith [mul_le_mul h1 h3 h4 (by linarith)]

lemma cutOk_six (h : 9 ≤ n) : CutOk n 6 (6 * n - 15) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨by omega, ?_, fun i h1 h2 => ?_⟩
  · have : 6 * (9 + m) - 15 = 39 + 6 * m := by omega
    rw [this]; nlinarith
  · have h3 : i ≤ 10 := by omega
    interval_cases i <;> omega

lemma CF.k7 {i pi j pj : ℕ} {c : ℚ} (h : CF n i pi j pj c) (h9 : 9 ≤ n) (h1 : 7 ≤ i) (h2 : 6 ≤ j) :
    (7 : ℚ) * n - 21 - pi ≤ c := by
  have := h.kl 7 _ (cutOk_seven h9) h1 (by omega)
  rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith

lemma CF.k6 {i pi j pj : ℕ} {c : ℚ} (h : CF n i pi j pj c) (h9 : 9 ≤ n) (h1 : 6 ≤ i) (h2 : 5 ≤ j) :
    (6 : ℚ) * n - 15 - pi ≤ c := by
  have := h.kl 6 _ (cutOk_six h9) h1 (by omega)
  rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith

/-- A linear bound for what such a part lacks. -/
def dm (p : ℕ) (Q : ℚ) : ℚ := if p = 0 then Q else Q / 2

lemma chord {p : ℕ} (hp : p ≤ 2) {Q d : ℚ} (h0 : 0 ≤ Q) (h1 : Q ≤ qm p) (hd : d ≤ max 0 (Q - p)) :
    d ≤ dm p Q := by
  refine hd.trans (max_le ?_ ?_) <;> interval_cases p <;> norm_num [qm, dm] at h1 ⊢ <;> linarith

set_option maxHeartbeats 1000000 in
/-- One other part, with two vertices. -/
lemma one_two (h9 : 9 ≤ n) (D : SD n s p 0 cl ch P) {pY r q : ℕ} (hpY : pY ≤ 2)
    (hS : 2 ≤ s + p) (hq : 2 * q ≤ r) (hp : p + pY + q = n)
    (hpar : (s + p + r + q) % 2 = 0) (htot : 2 * n + 1 ≤ s + 2 * p + (2 + pY) + r)
    {Q t c₁ c₂ d : ℚ} (hQ : 0 ≤ Q) (hQ2 : Q ≤ qm pY)
    (ht : 0 ≤ t) (hd : d ≤ max 0 (Q - pY)) (hd9 : 11 ≤ n ∨ (pY = 2 → d ≤ 0) ∨ 5 ≤ q)
    (C₁ : CF n (s + 2 * p) p (2 + pY + r) (pY + q) c₁) (h₁ : c₁ ≤ cl + ch + t)
    (C₂ : CF n (s + 2 * p + (2 + pY)) (p + pY) r q c₂)
    (h₂ : c₂ ≤ cl + ch + (n * (2 + pY) - 2 * pY - t - Q)) :
    (if (s + p) % 2 = 1 then (n : ℚ) else 0) + d ≤ P := by
  have hn : (9 : ℚ) ≤ n := by exact_mod_cast h9
  have hpQ : (n : ℚ) - pY - q = p := by rw [← hp]; push_cast; ring
  obtain ⟨g1, g2, g3⟩ := D.ge
  have hdm := chord hpY hQ hQ2 hd
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hd2 : d ≤ 2 := by
    refine hdm.trans ?_
    interval_cases pY <;> norm_num [qm, dm] at hQ2 ⊢ <;> linarith
  have k3 : (c₁ + c₂ - (n * (2 + pY) - 2 * pY - Q)) / 4 + p ≤ P := by linarith
  by_cases hodd : (s + p) % 2 = 1
  · rw [ite_eq_left hodd]
    by_cases h6 : s + 2 * p ≤ 6
    · have := D.pt (j := 3) (b := n + 1 - (s + 2 * p)) (by omega) (by omega)
      have h7 : ((n + 1 - 6 : ℕ) : ℚ) ≤ (n + 1 - (s + 2 * p) : ℕ) := by exact_mod_cast (by omega)
      rw [Nat.cast_sub (by omega)] at h7; push_cast at h7 this
      linarith
    push Not at h6
    by_cases hr : 6 ≤ r
    · have k1 := C₁.k7 h9 (by omega) (by omega)
      have k2 := C₂.k7 h9 (by omega) (by omega)
      clear C₁ C₂ D hd9 hd
      interval_cases pY <;> norm_num [qm, dm] at hQ2 hdm k1 k2 k3 ⊢ <;> linarith
    · have hr0 : r ≠ 0 := by rintro rfl; omega
      have k1 := C₁.sr
      have k2 := C₂.sr
      have hq2 : q ≤ 2 := by omega
      have hr5 : r ≤ 5 := by omega
      rw [← hpQ] at k3
      clear C₁ C₂ D h₁ h₂ hpQ g1 g2 g3 hp0 hd
      rcases hd9 with h | h | h
      · have hn : (11 : ℚ) ≤ n := by exact_mod_cast h
        interval_cases pY <;> norm_num [qm, dm] at hQ2 hdm <;> interval_cases r <;>
            interval_cases q <;> first
              | omega
              | (norm_num at k1 k2 k3 ⊢; linarith)
      · interval_cases pY <;> norm_num [qm, dm] at hQ2 hdm h <;> interval_cases r <;>
            interval_cases q <;> first
              | omega
              | (norm_num at k1 k2 k3 ⊢; linarith)
      · omega
  · rw [ite_eq_right hodd, zero_add]
    refine hd2.trans ?_
    by_cases h2 : 2 ≤ p
    · have : (2 : ℚ) ≤ p := by exact_mod_cast h2
      linarith
    by_cases hα : s + 2 * p ≤ n
    · have := D.pt (j := 2) (b := 1) hS (by omega)
      norm_num at this; linarith
    have k1 := C₁.k7 h9 (by omega) (by omega)
    have k2 := C₂.k7 h9 (by omega) (by omega)
    clear C₁ C₂ D
    interval_cases pY <;> norm_num at k1 k2 k3 ⊢ <;> linarith

set_option maxHeartbeats 1000000 in
/-- One other part, with three or more vertices, not big. -/
lemma one_many (h9 : 9 ≤ n) (D : SD n s p 0 cl ch P) {sY pY r q : ℕ} (hz : 3 ≤ sY + pY)
    (hS : 3 ≤ s + p) (hq : 2 * q ≤ r) (hp : p + pY + q = n)
    {t c₁ a e : ℚ} (he : 0 ≤ e) (hea : t / 2 - a ≤ e)
    (ha : a ≤ max (0 : ℚ) (2 * n - n * sY / 2 - 2 * pY))
    (C₁ : CF n (s + 2 * p) p (sY + 2 * pY + r) (pY + q) c₁) (h₁ : c₁ ≤ cl + ch + t) :
    (n : ℚ) ≤ P + e := by
  have hn : (9 : ℚ) ≤ n := by exact_mod_cast h9
  have hpQ : (n : ℚ) - pY - q = p := by rw [← hp]; push_cast; ring
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hpY0 : (0 : ℚ) ≤ pY := by positivity
  obtain ⟨g1, g2, g3⟩ := D.ge
  by_cases h6 : s + 2 * p ≤ 6
  · have := D.pt (j := 3) (b := n + 1 - (s + 2 * p)) (by omega) (by omega)
    have h7 : ((n + 1 - 6 : ℕ) : ℚ) ≤ (n + 1 - (s + 2 * p) : ℕ) := by exact_mod_cast (by omega)
    rw [Nat.cast_sub (by omega)] at h7; push_cast at h7 this
    linarith
  push Not at h6
  have k0 : p + c₁ / 2 - a ≤ P + e := by linarith
  by_cases ho : 6 ≤ sY + 2 * pY + r
  · have k1 := C₁.k7 h9 (by omega) (by omega)
    rcases max_choice (0 : ℚ) (2 * n - n * sY / 2 - 2 * pY) with h | h <;> rw [h] at ha
    · linarith
    · rcases (by omega : sY = 0 ∨ sY = 1 ∨ sY = 2 ∨ sY = 3 ∨ 4 ≤ sY) with h1 | h1 | h1 | h1 | h1
      · have : (3 : ℚ) ≤ pY := by exact_mod_cast (by omega : 3 ≤ pY)
        rw [h1] at ha; push_cast at ha; linarith
      · have : (2 : ℚ) ≤ pY := by exact_mod_cast (by omega : 2 ≤ pY)
        rw [h1] at ha; push_cast at ha; linarith
      · rw [h1] at ha; push_cast at ha; linarith
      · rw [h1] at ha; push_cast at ha; linarith
      · have : (4 : ℚ) ≤ sY := by exact_mod_cast h1
        nlinarith
  · have k1 := C₁.sr
    have h1 : sY ≤ 5 := by omega
    have h2 : pY ≤ 2 := by omega
    have h3 : r ≤ 2 := by omega
    have h4 : q ≤ 1 := by omega
    rw [← hpQ] at k0
    clear C₁ D g1 g2 g3 h₁ hea hpQ hp0
    rcases max_choice (0 : ℚ) (2 * n - n * sY / 2 - 2 * pY) with h | h <;> rw [h] at ha <;>
      interval_cases sY <;> interval_cases pY <;> first
        | omega
        | (interval_cases r <;> interval_cases q <;> first
            | omega
            | (norm_num at k1 k0 ha ⊢; linarith))

/-- One other part, which is big. -/
lemma one_big (h9 : 9 ≤ n) (D : SD n s p 0 cl ch P) {sY pY r q : ℕ} (hb : n < 2 * pY)
    (hS : 3 ≤ s + p) {t c₁ e : ℚ} (ht : 0 ≤ t) (hea : t / 4 ≤ e)
    (C₁ : CF n (s + 2 * p) p (sY + 2 * pY + r) (pY + q) c₁) (h₁ : c₁ ≤ cl + ch + t) :
    (n : ℚ) ≤ P + e := by
  have hn : (9 : ℚ) ≤ n := by exact_mod_cast h9
  have hp0 : (0 : ℚ) ≤ p := by positivity
  obtain ⟨g1, g2, g3⟩ := D.ge
  have h0 := D.l0; have h0' := D.h0
  by_cases h6 : s + 2 * p ≤ 6
  · have := D.pt (j := 3) (b := n + 1 - (s + 2 * p)) (by omega) (by omega)
    have h7 : ((n + 1 - 6 : ℕ) : ℚ) ≤ (n + 1 - (s + 2 * p) : ℕ) := by exact_mod_cast (by omega)
    rw [Nat.cast_sub (by omega)] at h7; push_cast at h7 this
    linarith
  have k1 := C₁.k7 h9 (by omega) (by omega)
  linarith

set_option maxHeartbeats 1000000 in
/-- Two other parts with two vertices each. -/
lemma two_two (h9 : 9 ≤ n) {pY pZ r q : ℕ} (hpY : pY ≤ 2) (hpZ : pZ ≤ 2)
    (D : SD n s p (2 + pY) cl ch P)
    (hS : 2 ≤ s + p) (hev : (s + p) % 2 = 0) (hq : 2 * q ≤ r) (hp : p + pY + pZ + q = n)
    {Q Q' t t' c₁ c₂ d d' : ℚ} (hQ : 0 ≤ Q) (hQ2 : Q ≤ qm pY)
    (hQ' : 0 ≤ Q') (hQ2' : Q' ≤ qm pZ)
    (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hd : d ≤ max 0 (Q - pY)) (hd' : d' ≤ max 0 (Q' - pZ))
    (hd9 : 11 ≤ n ∨ ((pY = 2 → d ≤ 0) ∧ (pZ = 2 → d' ≤ 0)) ∨ 5 ≤ q)
    (C₁ : CF n (s + 2 * p) p (2 + pY + (2 + pZ) + r) (pY + pZ + q) c₁) (h₁ : c₁ ≤ cl + ch + (t + t'))
    (C₂ : CF n (s + 2 * p + (2 + pY + (2 + pZ))) (p + pY + pZ) r q c₂)
    (h₂ : c₂ ≤ cl + ch + ((n * (2 + pY) - 2 * pY - t - Q) + (n * (2 + pZ) - 2 * pZ - t' - Q'))) :
    d + d' ≤ P := by
  have hn : (9 : ℚ) ≤ n := by exact_mod_cast h9
  have hp0 : (0 : ℚ) ≤ p := by positivity
  obtain ⟨g1, g2, g3⟩ := D.ge
  have f1 := chord hpY hQ hQ2 hd
  have f2 := chord hpZ hQ' hQ2' hd'
  have k3 : (c₁ + c₂ - ((n * (2 + pY) - 2 * pY - Q) + (n * (2 + pZ) - 2 * pZ - Q'))) / 4 + p ≤ P := by
    linarith
  have hd4 : d + d' ≤ 4 := by
    clear hd hd' hd9 k3
    interval_cases pY <;> interval_cases pZ <;> norm_num [qm, dm] at hQ2 hQ2' f1 f2 ⊢ <;> linarith
  by_cases h4 : 4 ≤ p
  · have : (4 : ℚ) ≤ p := by exact_mod_cast h4
    linarith
  by_cases hα : s + 2 * p + 2 + (2 + pY) ≤ n + 1
  · have := D.pt (j := 2) (b := 2) hS (by omega)
    norm_num at this; linarith
  by_cases hd2 : d + d' ≤ 2 ∧ (2 ≤ p ∨ s + 2 * p + 1 + (2 + pY) ≤ n + 1)
  · refine hd2.1.trans ?_
    rcases hd2.2 with h | h
    · have : (2 : ℚ) ≤ p := by exact_mod_cast h
      linarith
    · have := D.pt (j := 2) (b := 1) hS (by omega)
      norm_num at this; linarith
  have hr : 6 ≤ r := by
    rcases hd9 with h | ⟨h, h'⟩ | h
    · omega
    · by_contra hr
      refine hd2 ⟨?_, ?_⟩
      · clear hd2 k3 hd hd'
        interval_cases pY <;> interval_cases pZ <;> norm_num [qm, dm] at hQ2 hQ2' f1 f2 h h' ⊢ <;> linarith
      · omega
    · omega
  by_cases h7 : 7 ≤ s + 2 * p
  · have k1 := C₁.k7 h9 h7 (by omega)
    have k2 := C₂.k7 h9 (by omega) (by omega)
    clear C₁ C₂ D hd hd' hd9 hd2
    interval_cases pY <;> interval_cases pZ <;> norm_num [qm, dm] at hQ2 hQ2' f1 f2 k1 k2 k3 ⊢ <;> linarith
  · by_cases h6 : s + 2 * p = 6
    · have k1 := C₁.k6 h9 (by omega) (by omega)
      have k2 := C₂.k7 h9 (by omega) (by omega)
      clear C₁ C₂ D hd hd' hd9 hd2
      interval_cases pY <;> interval_cases pZ <;> norm_num [qm, dm] at hQ2 hQ2' f1 f2 k1 k2 k3 ⊢ <;>
        linarith
    · have := D.pt (j := 4) (b := 1) (by omega) (by omega)
      norm_num at this; linarith

set_option maxHeartbeats 1000000 in
/-- Two other parts, one with two vertices and one with three or more, not big. -/
lemma two_many (h9 : 9 ≤ n) (h10 : n ≠ 10) {pY sZ pZ r q : ℕ} (hpY : pY ≤ 2) (hz : 3 ≤ sZ + pZ) (hnb : 2 * pZ ≤ n)
    (D : SD n s p (2 + pY) cl ch P)
    (hS : 2 ≤ s + p) (hev : (s + p) % 2 = 0) (hq : 2 * q ≤ r) (hp : p + pY + pZ + q = n)
    {Q t t' c₁ c₂ d a e : ℚ} (hQ : 0 ≤ Q) (hQ2 : Q ≤ qm pY)
    (ht : 0 ≤ t) (ht' : 0 ≤ t') (hd : d ≤ max 0 (Q - pY))
    (hd9 : 11 ≤ n ∨ (pY = 2 → d ≤ 0) ∨ 5 ≤ q) (he : 0 ≤ e) (hea : t' / 2 - a ≤ e)
    (ha : a ≤ max (0 : ℚ) (2 * n - n * sZ / 2 - 2 * pZ))
    (C₁ : CF n (s + 2 * p) p (2 + pY + (sZ + 2 * pZ) + r) (pY + pZ + q) c₁) (h₁ : c₁ ≤ cl + ch + (t + t'))
    (C₂ : CF n (s + 2 * p + (2 + pY)) (p + pY) (sZ + 2 * pZ + r) (pZ + q) c₂)
    (h₂ : c₂ ≤ cl + ch + (n * (2 + pY) - 2 * pY - t - Q) + t') : d ≤ P + e := by
  have hn : (9 : ℚ) ≤ n := by exact_mod_cast h9
  have hp0 : (0 : ℚ) ≤ p := by positivity
  obtain ⟨g1, g2, g3⟩ := D.ge
  have f1 := chord hpY hQ hQ2 hd
  have hd2 : d ≤ 2 := by
    refine f1.trans ?_
    interval_cases pY <;> norm_num [qm, dm] at hQ2 ⊢ <;> linarith
  by_cases h4 : 2 ≤ p
  · have : (2 : ℚ) ≤ p := by exact_mod_cast h4
    linarith
  by_cases hα : s + 2 * p + 1 + (2 + pY) ≤ n + 1
  · have := D.pt (j := 2) (b := 1) hS (by omega)
    norm_num at this; linarith
  have k3 : (c₁ + c₂ - (n * (2 + pY) - 2 * pY - Q)) / 4 + p - a ≤ P + e := by linarith
  have k1 : (7 : ℚ) * n - 21 - p - (if n ≤ 10 then 3 else 0) ≤ c₁ := by
    by_cases h7 : 7 ≤ s + 2 * p
    · have := C₁.k7 h9 h7 (by omega)
      split_ifs <;> linarith
    · have k1 := C₁.k6 h9 (by omega) (by omega)
      rw [ite_eq_left (by omega)]
      have : (n : ℚ) ≤ 9 := by exact_mod_cast (by omega : n ≤ 9)
      linarith
  have k2 := C₂.k7 h9 (by omega) (by omega)
  have hsum : p + pZ + q = n - pY := by omega
  clear C₁ C₂ D hd h₁ h₂ hea g1 g2
  have hpq : pZ ≤ 2 ∨ sZ = 0 ∨ 1 ≤ sZ := by omega
  have a1 : a ≤ 2 * n - 6 - (if pZ = 3 then 0 else 2) := by
    refine ha.trans (max_le ?_ ?_)
    · split_ifs <;> linarith
    · rcases (by omega : (sZ = 0 ∧ pZ = 3) ∨ (sZ = 0 ∧ 4 ≤ pZ) ∨ (sZ = 1 ∧ 2 ≤ pZ) ∨ (2 ≤ sZ ∧ (sZ = 2 → 1 ≤ pZ))) with
        ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h, h']; norm_num
      · have : (4 : ℚ) ≤ pZ := by exact_mod_cast h'
        rw [h, ite_eq_right (by omega)]; push_cast; linarith
      · have : (2 : ℚ) ≤ pZ := by exact_mod_cast h'
        rw [h]; push_cast; split_ifs <;> linarith
      · have : (2 : ℚ) ≤ sZ := by exact_mod_cast h
        have h0 : (0 : ℚ) ≤ pZ := by positivity
        have : (n : ℚ) * 2 ≤ n * sZ := by nlinarith
        split_ifs <;> linarith
  have hd9' : 11 ≤ n ∨ (pY = 2 → d ≤ 0) ∨ n = 9 ∧ 5 ≤ q := by
    rcases hd9 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h' : 11 ≤ n
      · exact Or.inl h'
      · exact Or.inr (Or.inr ⟨by omega, h⟩)
  rcases hd9' with h | h | ⟨rfl, h⟩
  · have hn : (11 : ℚ) ≤ n := by exact_mod_cast h
    rw [ite_eq_right (by omega)] at k1
    have a1' : a ≤ 2 * n - 6 := a1.trans (by split_ifs <;> linarith)
    interval_cases pY <;> norm_num [qm, dm] at hQ2 f1 k1 k2 k3 ⊢ <;> linarith
  · have a1' : a ≤ 2 * n - 6 := a1.trans (by split_ifs <;> linarith)
    have k1' : (7 : ℚ) * n - 21 - p - 3 ≤ c₁ := le_trans (by split_ifs <;> linarith) k1
    rcases (by omega : pY = 2 ∨ pY ≤ 1) with h' | h'
    · have := h h'; linarith
    · interval_cases pY <;> norm_num [qm, dm] at hQ2 f1 k1' k2 k3 ⊢ <;> linarith
  · have k1' : (7 : ℚ) * 9 - 21 - p - 3 ≤ c₁ := le_trans (by split_ifs <;> norm_num) k1
    rcases (by omega : pY = 2 ∧ pZ ≠ 3 ∨ pY ≤ 1) with ⟨rfl, h'⟩ | h'
    · rw [ite_eq_right h'] at a1
      norm_num [qm, dm] at hQ2 f1 k1' k2 k3 a1 ⊢; linarith
    · have a1' : a ≤ 2 * 9 - 6 := a1.trans (by split_ifs <;> norm_num)
      interval_cases pY <;> norm_num [qm, dm] at hQ2 f1 k1' k2 k3 a1' ⊢ <;> linarith

set_option maxHeartbeats 1000000 in
/-- Two other parts, one with two vertices and one big. -/
lemma two_big (h9 : 9 ≤ n) {pY sZ pZ r q : ℕ} (hpY : pY ≤ 2) (hb : n < 2 * pZ)
    (D : SD n s p (2 + pY) cl ch P) (hS : 2 ≤ s + p) 
    {Q t t' c₁ c₂ d e : ℚ} (hQ : 0 ≤ Q) (hQ2 : Q ≤ qm pY)
    (ht : 0 ≤ t) (ht' : 0 ≤ t') (hd : d ≤ max 0 (Q - pY)) (hea : t' / 4 ≤ e)
    (C₁ : CF n (s + 2 * p) p (2 + pY + (sZ + 2 * pZ) + r) (pY + pZ + q) c₁) (h₁ : c₁ ≤ cl + ch + (t + t'))
    (C₂ : CF n (s + 2 * p + (2 + pY)) (p + pY) (sZ + 2 * pZ + r) (pZ + q) c₂)
    (h₂ : c₂ ≤ cl + ch + (n * (2 + pY) - 2 * pY - t - Q) + t') : d ≤ P + e := by
  have hn : (9 : ℚ) ≤ n := by exact_mod_cast h9
  have hp0 : (0 : ℚ) ≤ p := by positivity
  obtain ⟨g1, g2, g3⟩ := D.ge
  have h0 := D.l0; have h0' := D.h0
  have f1 := chord hpY hQ hQ2 hd
  have hd2 : d ≤ 2 := by
    refine f1.trans ?_
    interval_cases pY <;> norm_num [qm, dm] at hQ2 ⊢ <;> linarith
  by_cases h4 : 2 ≤ p
  · have : (2 : ℚ) ≤ p := by exact_mod_cast h4
    linarith
  by_cases hα : s + 2 * p + 1 + (2 + pY) ≤ n + 1
  · have := D.pt (j := 2) (b := 1) hS (by omega)
    norm_num at this; linarith
  have k3 : (c₁ + c₂ - (n * (2 + pY) - 2 * pY - Q)) / 8 + p ≤ P + e := by linarith
  have k1 := C₁.k6 h9 (by omega) (by omega)
  have k2 := C₂.k7 h9 (by omega) (by omega)
  clear C₁ C₂ D
  interval_cases pY <;> norm_num [qm, dm] at hQ2 f1 k1 k2 k3 ⊢ <;> linarith

end StraightOdd
