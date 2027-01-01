import StraightOdd.Scheme

/-! No block lacks anything if `n ≥ 9` (`SHORT_ABAC.md`, section 6). -/

namespace StraightOdd

variable {n : ℕ} {σ : Scheme n}

lemma Sg.sd {s p j δ : ℕ} {cl ch tO P : ℚ} (h9 : 9 ≤ n) (hγ : σ.γ = 1) (h : Sg n s p j σ cl ch tO P)
    (hP : Pt n s p δ cl ch) : SD n s p δ cl ch P := by
  have hn : (9 : ℚ) ≤ n := by exact_mod_cast h9
  have h1 := σ.hμ
  rw [hγ] at h1
  have h2 : σ.μ = 1 / 2 := by
    have : (σ.μ - 1 / 2) * (2 * n - 2) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h <;> linarith
  refine ⟨h.l0, h.h0, hP.1, hP.2, ?_⟩
  have := h.pay
  rw [hγ, h2] at this; linarith

lemma pairPay_ge {pY : ℕ} {Q t : ℚ} (hn : 9 ≤ n) (hpY : pY ≤ 2) (hQ2 : Q ≤ qm pY) (ht : 0 ≤ t) :
    (n : ℚ) - max 0 (Q - σ.pr pY) ≤ pairPay n σ pY Q t := by
  have hn : (9 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ (n * (2 + pY) - 2 * pY - 2 * Q : ℚ) := by
    interval_cases pY <;> norm_num [qm] at hQ2 ⊢ <;> linarith
  have := mul_nonneg (le_max_left 0 (σ.pr pY - Q)) (div_nonneg ht h1)
  unfold pairPay; linarith

/-- **The rules for `n ≥ 9`.** -/
theorem rules_nine (G : Prop) (h9 : 9 ≤ n) (hodd : n % 2 = 1) (hγ : σ.γ = 1) (hθ : G → 1 / 4 ≤ σ.θ)
    (hpr : ∀ p : ℕ, (p : ℚ) ≤ σ.pr p) (hls : ∀ s p : ℕ, (p : ℚ) ≤ σ.ls s p)
    (h4 : 11 ≤ n ∨ σ.pr 2 = 4 ∨ G) : Rules n σ G := by
  have hn : (9 : ℚ) ≤ n := by exact_mod_cast h9
  have hd : ∀ (pY : ℕ) (Q : ℚ), max 0 (Q - σ.pr pY) ≤ max 0 (Q - pY) := fun pY Q =>
    max_le_max le_rfl (by have := hpr pY; linarith)
  have hd9 : ∀ {pY q : ℕ} {Q : ℚ}, Q ≤ qm pY → (G → n < 2 * q) →
      11 ≤ n ∨ (pY = 2 → max 0 (Q - σ.pr pY) ≤ 0) ∨ 5 ≤ q := by
    intro pY q Q hQ hG
    rcases h4 with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_)
      rintro rfl
      rw [h]; norm_num [qm] at hQ
      exact max_le le_rfl (by linarith)
    · exact Or.inr (Or.inr (by have := hG h; omega))
  have hm : ∀ {sY pY : ℕ} {t : ℚ}, ∃ a e : ℚ, 0 ≤ e ∧ t / 2 - a ≤ e ∧
      a ≤ max (0 : ℚ) (2 * n - n * sY / 2 - 2 * pY) ∧ manyPay n σ sY pY t = n + e := by
    intro sY pY t
    refine ⟨max 0 (capA n sY pY - σ.ls sY pY), _, le_max_left _ _, le_max_right _ _, ?_, rfl⟩
    refine max_le_max le_rfl ?_
    have := hls sY pY
    unfold capA; linarith
  constructor
  · rw [hγ]
  · omega
  · intro pY Q t hp h0 hQ ht
    have h1 := pairPay_ge (σ := σ) h9 hp hQ ht
    have h2 := chord hp h0 hQ (hd pY Q)
    have h3 : dm pY Q ≤ 2 := by
      interval_cases pY <;> norm_num [qm, dm] at hQ ⊢ <;> linarith
    linarith
  · intro s p pY r q cl ch P Q t c₁ c₂ hpY hS hq hp hpar htot hG D hP hQ hQ2 ht ht2 C₁ h₁ C₂ h₂
    have := one_two h9 (D.sd h9 hγ hP) hpY hS hq hp (by omega) htot hQ hQ2 ht (hd pY Q) (hd9 hQ2 hG) C₁ h₁ C₂ h₂
    have h5 := pairPay_ge (σ := σ) h9 hpY hQ2 ht
    split_ifs at this ⊢ <;> linarith
  · intro s p sY pY r q cl ch P t c₁ c₂ hz hb hS ho hq hp hpar htot hG D hP ht ht2 C₁ h₁ C₂ h₂
    obtain ⟨a, e, he, hea, ha, hpay⟩ := hm (sY := sY) (pY := pY) (t := t)
    have := one_many h9 (D.sd h9 hγ hP) hz hS hq hp he hea ha C₁ h₁
    rw [hpay]; linarith
  · intro hG s p sY pY r q cl ch P t c₁ c₂ hz hb hS ho hq hp hpar htot D hP ht ht2 C₁ h₁ C₂ h₂
    have := one_big h9 (D.sd h9 hγ hP) hb hS ht (e := σ.θ * t)
      (by have := mul_le_mul_of_nonneg_right (hθ hG) ht; linarith) C₁ h₁
    linarith
  · intro s p pY pZ r q cl ch P Q Q' t t' c₁ c₂ c₃ c₄ hpY hpZ hS hev hq hp hpar htot hG D hP hP' hQ hQ2 ht ht2
      hQ' hQ2' ht' ht2' C₁ h₁ C₂ h₂ C₃ h₃ C₄ h₄
    have h6 : 11 ≤ n ∨ ((pY = 2 → max 0 (Q - σ.pr pY) ≤ 0) ∧ (pZ = 2 → max 0 (Q' - σ.pr pZ) ≤ 0)) ∨ 5 ≤ q := by
      rcases hd9 hQ2 hG with h | h | h
      · exact Or.inl h
      · rcases hd9 hQ2' hG with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inr h)
    have := two_two h9 hpY hpZ (D.sd h9 hγ hP) hS hev hq hp hQ hQ2 hQ' hQ2' ht ht' (hd pY Q) (hd pZ Q') h6
      C₁ h₁ C₂ h₂
    have h5 := pairPay_ge (σ := σ) h9 hpY hQ2 ht
    have h5' := pairPay_ge (σ := σ) h9 hpZ hQ2' ht'
    linarith
  · intro s p pY sZ pZ r q cl ch P Q t t' c₁ c₂ c₃ c₄ hpY hz hb hS hev hq hp hpar htot hG D hP hP' hQ hQ2 ht ht2
      ht' ht2' C₁ h₁ C₂ h₂ C₃ h₃ C₄ h₄
    obtain ⟨a, e, he, hea, ha, hpay⟩ := hm (sY := sZ) (pY := pZ) (t := t')
    have := two_many h9 (by omega) hpY hz hb (D.sd h9 hγ hP) hS hev hq hp hQ hQ2 ht ht' (hd pY Q) (hd9 hQ2 hG)
      he hea ha C₁ h₁ C₃ h₃
    have h5 := pairPay_ge (σ := σ) h9 hpY hQ2 ht
    rw [hpay]; linarith
  · intro hG s p pY sZ pZ r q cl ch P Q t t' c₁ c₂ c₃ c₄ hpY hz hb hS hev hq hp hpar htot D hP hP' hQ hQ2 ht ht2
      ht' ht2' C₁ h₁ C₂ h₂ C₃ h₃ C₄ h₄
    have := two_big h9 hpY hb (D.sd h9 hγ hP) hS hQ hQ2 ht ht' (hd pY Q) (e := σ.θ * t')
      (by have := mul_le_mul_of_nonneg_right (hθ hG) ht'; linarith) C₁ h₁ C₃ h₃
    have h5 := pairPay_ge (σ := σ) h9 hpY hQ2 ht
    linarith

theorem rules_nine₁ (h5 : 5 ≤ n) (h9 : 9 ≤ n) (hodd : n % 2 = 1) :
    Rules n (sch1 n 1 h5 hodd le_rfl (by norm_num)) False := by
  refine rules_nine False h9 hodd rfl False.elim (fun p => ?_) (fun s p => ?_) (Or.inr (Or.inl ?_))
  · change (p : ℚ) ≤ if p = 2 then (4 : ℚ) else 1 * p
    split_ifs with h
    · rw [h]; norm_num
    · linarith
  · change (p : ℚ) ≤ 19 / 10 * p
    have : (0 : ℚ) ≤ p := by positivity
    linarith
  · rfl

theorem rules_nine₂ (h5 : 5 ≤ n) (h9 : 9 ≤ n) (hodd : n % 2 = 1) :
    Rules n (sch2 n 1 2 (1 / 4) h5 hodd le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)) True := by
  refine rules_nine True h9 hodd rfl (fun _ => le_rfl) (fun p => ?_) (fun s p => ?_) (Or.inr (Or.inr trivial))
  · change (p : ℚ) ≤ if p = 2 then (2 : ℚ) else 1 * p
    split_ifs with h
    · rw [h]; norm_num
    · linarith
  · change (p : ℚ) ≤ if 2 * p + 1 = n ∧ s ≤ 2 then (n + 3 : ℚ) / 2 - (if s = 0 then 0 else 1) else 1 * p
    split_ifs with h h'
    · have : (2 * p + 1 : ℚ) = n := by exact_mod_cast h.1
      linarith
    · have : (2 * p + 1 : ℚ) = n := by exact_mod_cast h.1
      linarith
    · linarith

end StraightOdd
