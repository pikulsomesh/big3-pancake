import StraightOdd.Small

/-! The rules for `n = 7` and `n = 5` from the checks. -/

namespace StraightOdd

lemma Pt.mono {n s p d d' : ℕ} {cl ch : ℚ} (h : Pt n s p d cl ch) (hd : d ≤ d') : Pt n s p d' cl ch := by
  have h1 : (d : ℚ) ≤ d' := by exact_mod_cast hd
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ s)
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ 2 * p)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma Sg.of {n s p j j' : ℕ} {σ : Scheme n} {cl ch tO t' P : ℚ} (h : Sg n s p j σ cl ch tO P) (h1 : j = j')
    (h2 : tO = t') : Sg n s p j' σ cl ch t' P := by subst h1 h2; exact h

variable {n : ℕ} {σ : Scheme n} {A : Par}

lemma pair_get (hA : A.Ok n σ) (h5 : 5 ≤ n) {p : ℕ} (hp : p ≤ 2) {Q t : ℚ} (ht : 0 ≤ t) (hQ : 0 ≤ Q)
    (hQ2 : Q ≤ qm p) (hD : t + 2 * Q ≤ n * (2 + p) - 2 * p) :
    ∃ x ∈ Ps n A, x.k = 2 + p ∧ x.p = p ∧ (x.D : ℚ) = n * (2 + p) - 2 * p ∧
      x.Sem (2 * A.h) t Q (pairPay n σ p Q t) := by
  have hp3 : p ∈ [0, 1, 2] := by interval_cases p <;> simp
  rcases pair_sem hA h5 hp ht hQ hQ2 hD with ⟨h, h'⟩ | ⟨h, h'⟩
  · refine ⟨_, ?_, rfl, rfl, by simp [pairHi], h'⟩
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hp3, h⟩))
  · refine ⟨_, ?_, rfl, rfl, by simp [pairLo], h'⟩
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hp3, h⟩))

lemma mem_Ms {s p : ℕ} (hs : s ≤ 3) (h3 : 3 ≤ s + p) (hp : 2 * p ≤ n) : (s, p) ∈ Ms n := by
  refine List.mem_flatMap.2 ⟨p, List.mem_range.2 (by omega), List.mem_map.2 ⟨s, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩⟩
  · interval_cases s <;> simp
  · simpa using h3

set_option maxHeartbeats 1000000 in
/-- **The rules from the checks.** -/
theorem rules_of_checks {K : List (ℕ × ℕ)} {cs : List Cert} {G : Bool} (h5 : 5 ≤ n) (hA : A.Ok n σ)
    (hK : ∀ x ∈ K, CutOk n x.1 x.2) (hC : Checks n K A cs G) (γ1 : 1 ≤ σ.γ)
    (γ5 : n = 5 → 19 / 10 ≤ σ.γ ∨ G = true)
    (hpair : ∀ pY Q t, pY ≤ 2 → 0 ≤ Q → Q ≤ qm pY → 0 ≤ t → (2 * n : ℚ) ≤ 3 * pairPay n σ pY Q t) :
    Rules n σ (G = true) := by
  have hh : 0 ≤ A.h := hA.h0.le
  have hg : 0 ≤ A.g := by
    have h1 : (0 : ℚ) < A.h := by exact_mod_cast hA.h0
    have h2 : (0 : ℚ) ≤ A.g := by rw [← hA.g]; exact mul_nonneg σ.γ0 (by linarith)
    exact_mod_cast h2
  have n1 : 1 ≤ n := by omega
  have ek : noP.k = 0 := rfl
  have ep : noP.p = 0 := rfl
  have eD : (noP.D : ℚ) = 0 := by simp [noP]
  constructor
  · exact γ1
  · exact γ5
  · exact hpair
  · intro s p pY r q cl ch P Q t c₁ c₂ hpY hS hq hp hpar htot hG D hP hQ hQ2 ht ht2 C₁ h₁ C₂ h₂
    obtain ⟨x, hx, xk, xp, xD, xS⟩ := pair_get hA h5 hpY ht hQ hQ2 ht2
    have hl := fast_loop n1 hh hg (List.all_eq_true.1 hC.p1 x hx)
    have := loop_sound (r := r) (q := q) (s := s) (p := p) (c₁ := c₁) (c₂ := c₂) (c₃ := c₂) (c₄ := c₁) h5 hA hK hl
      ⟨by omega, hS, by simp, hq, by omega, by omega, hG, fun _ => by omega⟩ xS noP_sem
      (D.of (by omega) (by ring)) (hP.mono (by omega)) (fun _ => hP.mono (by omega))
      (C₁.of (by omega) rfl (by omega) (by omega)) (by linarith)
      (fun _ => ⟨C₂.of (by omega) (by omega) rfl rfl, by rw [xD, eD]; linarith⟩)
      (C₂.of (by omega) (by omega) (by omega) (by omega)) (by rw [xD]; linarith)
      (fun _ => ⟨C₁.of (by omega) (by omega) (by omega) (by omega), by rw [eD]; linarith⟩)
      (by rw [xD]; exact ht2) (fun _ => by rw [eD]; linarith) hQ le_rfl
    rw [add_zero] at this
    refine le_trans (le_of_eq ?_) this
    by_cases h : (s + p) % 2 = 1
    · rw [ite_eq_left h, ite_eq_right (by omega)]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_left ⟨rfl, by omega⟩]
  · intro s p sY pY r q cl ch P t c₁ c₂ hz hb hS ho hq hp hpar htot hG D hP ht ht2 C₁ h₁ C₂ h₂
    by_cases h3 : sY ≤ 3
    · have hl := fast_loop n1 hh hg (List.all_eq_true.1 hC.m1 _ (mem_Ms h3 hz hb))
      dsimp only at hl
      have yS := many_sem hA h3 hz hb ht
      have yk : (many n A sY pY).k = sY + 2 * pY := rfl
      have yp : (many n A sY pY).p = pY := rfl
      have yD : ((many n A sY pY).D : ℚ) = n * (sY + 2 * pY) - 2 * pY := by simp [many]
      generalize many n A sY pY = y at hl yS yk yp yD
      have := loop_sound (r := r) (q := q) (s := s) (p := p) (c₁ := c₁) (c₂ := c₂) (c₃ := c₁) (c₄ := c₂) h5 hA hK hl
        ⟨by omega, by omega, by simpa using ho, hq, by omega, by omega, hG, fun _ => by omega⟩ noP_sem yS
        (D.of (by omega) (by ring)) (hP.mono (by omega)) (fun _ => hP.mono (by omega))
        (C₁.of (by omega) rfl (by omega) (by omega)) (by linarith)
        (fun _ => ⟨C₂.of (by omega) (by omega) rfl rfl, by rw [yD, eD]; linarith⟩)
        (C₁.of (by omega) (by omega) (by omega) (by omega)) (by rw [eD]; linarith)
        (fun _ => ⟨C₂.of (by omega) (by omega) (by omega) (by omega), by rw [yD]; linarith⟩)
        (by rw [eD]; linarith) (fun _ => by rw [yD]; linarith) le_rfl le_rfl
      rw [zero_add, ite_eq_right (by simp)] at this
      push_cast at this; exact this
    · have hl := fast_loop n1 hh hg (List.all_eq_true.1 hC.l1 pY (List.mem_range.2 (by omega)))
      have yS := large_sem (p := pY) hA (by omega : 4 ≤ sY) ht
      have yk : (large n A pY).k = 0 := rfl
      have yp : (large n A pY).p = pY := rfl
      generalize large n A pY = y at hl yS yk yp
      have := loop_sound (r := sY + 2 * pY + r) (q := q) (s := s) (p := p) (c₁ := c₁) (c₂ := c₂) (c₃ := c₁) (c₄ := c₂)
        h5 hA hK hl
        ⟨by omega, by omega, by simpa using ho, by omega, by omega, by omega, hG, fun _ => by omega⟩ noP_sem yS
        (D.of (by omega) (by ring)) (hP.mono (by omega)) (fun h => by cases h)
        (C₁.of (by omega) rfl (by omega) (by omega)) (by linarith)
        (fun h => by cases h)
        (C₁.of (by omega) (by omega) (by omega) (by omega)) (by rw [eD]; linarith)
        (fun h => by cases h)
        (by rw [eD]; linarith) (fun h => by cases h) le_rfl le_rfl
      rw [zero_add, ite_eq_right (by simp)] at this
      push_cast at this; exact this
  · rintro rfl s p sY pY r q cl ch P t c₁ c₂ hz hb hS ho hq hp hpar htot D hP ht ht2 C₁ h₁ C₂ h₂
    have hl := fast_loop n1 hh hg (List.all_eq_true.1 (hC.b1 rfl) pY
      (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa using hb⟩))
    have yS := big_sem (p := pY) hA ht
    have yk : (bigP n A pY).k = 0 := rfl
    have yp : (bigP n A pY).p = pY := rfl
    generalize bigP n A pY = y at hl yS yk yp
    have := loop_sound (r := sY + 2 * pY + r) (q := q) (s := s) (p := p) (c₁ := c₁) (c₂ := c₂) (c₃ := c₁) (c₄ := c₂)
      h5 hA hK hl
      ⟨by omega, by omega, by simpa using ho, by omega, by omega, by omega, (fun h => by cases h), fun _ => by omega⟩
      noP_sem yS
      (D.of (by omega) (by ring)) (hP.mono (by omega)) (fun h => by cases h)
      (C₁.of (by omega) rfl (by omega) (by omega)) (by linarith)
      (fun h => by cases h)
      (C₁.of (by omega) (by omega) (by omega) (by omega)) (by rw [eD]; linarith)
      (fun h => by cases h)
      (by rw [eD]; linarith) (fun h => by cases h) le_rfl le_rfl
    rw [zero_add, ite_eq_right (by simp)] at this
    push_cast at this; exact this
  · intro s p pY pZ r q cl ch P Q Q' t t' c₁ c₂ c₃ c₄ hpY hpZ hS hev hq hp hpar htot hG D hP hP' hQ hQ2 ht ht2
      hQ' hQ2' ht' ht2' C₁ h₁ C₂ h₂ C₃ h₃ C₄ h₄
    obtain ⟨x, hx, xk, xp, xD, xS⟩ := pair_get hA h5 hpY ht hQ hQ2 ht2
    obtain ⟨y, hy, yk, yp, yD, yS⟩ := pair_get hA h5 hpZ ht' hQ' hQ2' ht2'
    have hl := fast_loop n1 hh hg (List.all_eq_true.1 (List.all_eq_true.1 hC.p2 x hx) y hy)
    have := loop_sound (r := r) (q := q) (s := s) (p := p) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) h5 hA hK hl
      ⟨by omega, hS, by simpa using hev, hq, by omega, by omega, hG, fun _ => by omega⟩ xS yS
      (D.of (by omega) rfl) (hP.mono (by omega)) (fun _ => hP'.mono (by omega))
      (C₁.of rfl rfl (by omega) (by omega)) h₁
      (fun _ => ⟨C₂.of (by omega) (by omega) rfl rfl, by rw [xD, yD]; linarith⟩)
      (C₃.of (by omega) (by omega) (by omega) (by omega)) (by rw [xD]; linarith)
      (fun _ => ⟨C₄.of (by omega) (by omega) (by omega) (by omega), by rw [yD]; linarith⟩)
      (by rw [xD]; exact ht2) (fun _ => by rw [yD]; exact ht2') hQ hQ'
    rw [ite_eq_right (by simp)] at this
    push_cast at this; exact this
  · intro s p pY sZ pZ r q cl ch P Q t t' c₁ c₂ c₃ c₄ hpY hz hb hS hev hq hp hpar htot hG D hP hP' hQ hQ2 ht ht2
      ht' ht2' C₁ h₁ C₂ h₂ C₃ h₃ C₄ h₄
    obtain ⟨x, hx, xk, xp, xD, xS⟩ := pair_get hA h5 hpY ht hQ hQ2 ht2
    by_cases h3 : sZ ≤ 3
    · have hl := fast_loop n1 hh hg (List.all_eq_true.1 (List.all_eq_true.1 hC.m2 _ (mem_Ms h3 hz hb)) x hx)
      dsimp only at hl
      have yS := many_sem hA h3 hz hb ht'
      have yk : (many n A sZ pZ).k = sZ + 2 * pZ := rfl
      have yp : (many n A sZ pZ).p = pZ := rfl
      have yD : ((many n A sZ pZ).D : ℚ) = n * (sZ + 2 * pZ) - 2 * pZ := by simp [many]
      generalize many n A sZ pZ = y at hl yS yk yp yD
      have := loop_sound (r := r) (q := q) (s := s) (p := p) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) h5 hA hK hl
        ⟨by omega, hS, by simpa using hev, hq, by omega, by omega, hG, fun _ => by omega⟩ xS yS
        (D.of (by omega) rfl) (hP.mono (by omega)) (fun _ => hP'.mono (by omega))
        (C₁.of rfl rfl (by omega) (by omega)) h₁
        (fun _ => ⟨C₂.of (by omega) (by omega) rfl rfl, by rw [xD, yD]; linarith⟩)
        (C₃.of (by omega) (by omega) (by omega) (by omega)) (by rw [xD]; linarith)
        (fun _ => ⟨C₄.of (by omega) (by omega) (by omega) (by omega), by rw [yD]; linarith⟩)
        (by rw [xD]; exact ht2) (fun _ => by rw [yD]; linarith) hQ le_rfl
      rw [ite_eq_right (by simp)] at this
      push_cast at this; exact this
    · have hl := fast_loop n1 hh hg (List.all_eq_true.1 (List.all_eq_true.1 hC.l2 pZ (List.mem_range.2 (by omega))) x hx)
      have yS := large_sem (p := pZ) hA (by omega : 4 ≤ sZ) ht'
      have yk : (large n A pZ).k = 0 := rfl
      have yp : (large n A pZ).p = pZ := rfl
      generalize large n A pZ = y at hl yS yk yp
      have := loop_sound (r := sZ + 2 * pZ + r) (q := q) (s := s) (p := p) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
        h5 hA hK hl
        ⟨by omega, hS, by simpa using hev, by omega, by omega, by omega, hG, fun _ => by omega⟩ xS yS
        (D.of (by omega) rfl) (hP.mono (by omega)) (fun h => by cases h)
        (C₁.of rfl rfl (by omega) (by omega)) h₁
        (fun h => by cases h)
        (C₃.of (by omega) (by omega) (by omega) (by omega)) (by rw [xD]; linarith)
        (fun h => by cases h)
        (by rw [xD]; exact ht2) (fun h => by cases h) hQ le_rfl
      rw [ite_eq_right (by simp)] at this
      push_cast at this; exact this
  · rintro rfl s p pY sZ pZ r q cl ch P Q t t' c₁ c₂ c₃ c₄ hpY hz hb hS hev hq hp hpar htot D hP hP' hQ hQ2 ht ht2
      ht' ht2' C₁ h₁ C₂ h₂ C₃ h₃ C₄ h₄
    obtain ⟨x, hx, xk, xp, xD, xS⟩ := pair_get hA h5 hpY ht hQ hQ2 ht2
    have hl := fast_loop n1 hh hg (List.all_eq_true.1 (List.all_eq_true.1 (hC.b2 rfl) pZ
      (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa using hb⟩)) x hx)
    have yS := big_sem (p := pZ) hA ht'
    have yk : (bigP n A pZ).k = 0 := rfl
    have yp : (bigP n A pZ).p = pZ := rfl
    generalize bigP n A pZ = y at hl yS yk yp
    have := loop_sound (r := sZ + 2 * pZ + r) (q := q) (s := s) (p := p) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
      h5 hA hK hl
      ⟨by omega, hS, by simpa using hev, by omega, by omega, by omega, (fun h => by cases h), fun _ => by omega⟩ xS yS
      (D.of (by omega) rfl) (hP.mono (by omega)) (fun h => by cases h)
      (C₁.of rfl rfl (by omega) (by omega)) h₁
      (fun h => by cases h)
      (C₃.of (by omega) (by omega) (by omega) (by omega)) (by rw [xD]; linarith)
      (fun h => by cases h)
      (by rw [xD]; exact ht2) (fun h => by cases h) hQ le_rfl
    rw [ite_eq_right (by simp)] at this
    push_cast at this; exact this

lemma cutOk_K7 : ∀ x ∈ K7, CutOk 7 x.1 x.2 := by
  intro x hx
  simp only [K7, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num, fun i h1 h2 => by
      dsimp only at h1 h2 ⊢
      have h3 : i ≤ 8 := by omega
      interval_cases i <;> omega⟩

lemma cutOk_K5 : ∀ x ∈ K5, CutOk 5 x.1 x.2 := by
  intro x hx
  simp only [K5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num, fun i h1 h2 => by
      dsimp only at h1 h2 ⊢
      have h3 : i ≤ 6 := by omega
      interval_cases i <;> omega⟩

lemma ok_a4 {n : ℕ} (σ : Scheme n) (s p : ℕ) (hs : 4 ≤ s) : capA n s p ≤ σ.ls s p := by
  have h1 : (4 : ℚ) ≤ s := by exact_mod_cast hs
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ n)
  have h3 : (0 : ℚ) ≤ p := by positivity
  have := σ.ls0 s p
  unfold capA; linarith

lemma pairPay_half {pY : ℕ} {Q t d : ℚ} (h5 : 5 ≤ n) (hpY : pY ≤ 2) (hQ2 : Q ≤ qm pY) (ht : 0 ≤ t) (d0 : 0 ≤ d)
    (hd : Q - σ.pr pY ≤ d) : (n : ℚ) - d ≤ pairPay n σ pY Q t := by
  have hn : (5 : ℚ) ≤ n := by exact_mod_cast h5
  have h1 : 0 ≤ (n * (2 + pY) - 2 * pY - 2 * Q : ℚ) := by
    interval_cases pY <;> norm_num [qm] at hQ2 ⊢ <;> linarith
  have := mul_nonneg (le_max_left 0 (σ.pr pY - Q)) (div_nonneg ht h1)
  have := max_le d0 hd
  unfold pairPay; linarith

lemma ok71 : A71.Ok 7 (sch1 7 (19 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) where
  h0 := by norm_num [A71]
  g := by norm_num [A71, sch1]
  m := by norm_num [A71, sch1]
  th := by norm_num [A71, sch1]
  pr p hp := by interval_cases p <;> norm_num [A71, sch1]
  fl p hp := by interval_cases p <;> norm_num [A71, sch1]
  ce p hp := by interval_cases p <;> norm_num [A71, sch1]
  sd p hp := by interval_cases p <;> norm_num [A71, sch1]
  sl p hp := by interval_cases p <;> norm_num [A71, sch1]
  sn p hp := by interval_cases p <;> norm_num [A71, sch1]
  hi p hp := by interval_cases p <;> norm_num [A71, sch1, qm, Nat.ble]
  lo p hp := by interval_cases p <;> norm_num [A71, sch1, qm, Nat.ble]
  a s hs p hz hp := by
    have : p ≤ 3 := by omega
    interval_cases s <;> interval_cases p <;> first | omega | norm_num [A71, sch1, capA]
  a4 := ok_a4 _

lemma ok72 : A72.Ok 7 (sch2 7 1 2 (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) where
  h0 := by norm_num [A72]
  g := by norm_num [A72, sch2]
  m := by norm_num [A72, sch2]
  th := by norm_num [A72, sch2]
  pr p hp := by interval_cases p <;> norm_num [A72, sch2]
  fl p hp := by interval_cases p <;> norm_num [A72, sch2]
  ce p hp := by interval_cases p <;> norm_num [A72, sch2]
  sd p hp := by interval_cases p <;> norm_num [A72, sch2]
  sl p hp := by interval_cases p <;> norm_num [A72, sch2]
  sn p hp := by interval_cases p <;> norm_num [A72, sch2]
  hi p hp := by interval_cases p <;> norm_num [A72, sch2, qm, Nat.ble]
  lo p hp := by interval_cases p <;> norm_num [A72, sch2, qm, Nat.ble]
  a s hs p hz hp := by
    have : p ≤ 3 := by omega
    interval_cases s <;> interval_cases p <;> first | omega | norm_num [A72, sch2, capA]
  a4 := ok_a4 _

lemma ok51 : A51.Ok 5 (sch1 5 (19 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) where
  h0 := by norm_num [A51]
  g := by norm_num [A51, sch1]
  m := by norm_num [A51, sch1]
  th := by norm_num [A51, sch1]
  pr p hp := by interval_cases p <;> norm_num [A51, sch1]
  fl p hp := by interval_cases p <;> norm_num [A51, sch1]
  ce p hp := by interval_cases p <;> norm_num [A51, sch1]
  sd p hp := by interval_cases p <;> norm_num [A51, sch1]
  sl p hp := by interval_cases p <;> norm_num [A51, sch1]
  sn p hp := by interval_cases p <;> norm_num [A51, sch1]
  hi p hp := by interval_cases p <;> norm_num [A51, sch1, qm, Nat.ble]
  lo p hp := by interval_cases p <;> norm_num [A51, sch1, qm, Nat.ble]
  a s hs p hz hp := by
    have : p ≤ 2 := by omega
    interval_cases s <;> interval_cases p <;> first | omega | norm_num [A51, sch1, capA]
  a4 := ok_a4 _

lemma ok52 : A52.Ok 5 (sch2 5 (7 / 5) 3 (2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) where
  h0 := by norm_num [A52]
  g := by norm_num [A52, sch2]
  m := by norm_num [A52, sch2]
  th := by norm_num [A52, sch2]
  pr p hp := by interval_cases p <;> norm_num [A52, sch2]
  fl p hp := by interval_cases p <;> norm_num [A52, sch2]
  ce p hp := by interval_cases p <;> norm_num [A52, sch2]
  sd p hp := by interval_cases p <;> norm_num [A52, sch2]
  sl p hp := by interval_cases p <;> norm_num [A52, sch2]
  sn p hp := by interval_cases p <;> norm_num [A52, sch2]
  hi p hp := by interval_cases p <;> norm_num [A52, sch2, qm, Nat.ble]
  lo p hp := by interval_cases p <;> norm_num [A52, sch2, qm, Nat.ble]
  a s hs p hz hp := by
    have : p ≤ 2 := by omega
    interval_cases s <;> interval_cases p <;> first | omega | norm_num [A52, sch2, capA]
  a4 := ok_a4 _

theorem rules71 : Rules 7 (sch1 7 (19 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) False := by
  have := rules_of_checks (by norm_num) ok71 cutOk_K7 checks71 (by norm_num [sch1]) (by norm_num)
    (fun pY Q t hp h0 hQ ht => by
      have := pairPay_half (σ := sch1 7 (19 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (d := 7 / 3)
        (by norm_num) hp hQ ht (by norm_num) (by
          interval_cases pY <;> norm_num [qm, sch1] at hQ ⊢ <;> linarith)
      push_cast at this ⊢; linarith)
  rwa [show (false = true) = False by simp] at this

theorem rules72 : Rules 7 (sch2 7 1 2 (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) True := by
  have := rules_of_checks (by norm_num) ok72 cutOk_K7 checks72 (by norm_num [sch2]) (by norm_num)
    (fun pY Q t hp h0 hQ ht => by
      have := pairPay_half (σ := sch2 7 1 2 (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)) (d := 7 / 3)
        (by norm_num) hp hQ ht (by norm_num) (by
          interval_cases pY <;> norm_num [qm, sch2] at hQ ⊢ <;> linarith)
      push_cast at this ⊢; linarith)
  rwa [show (true = true) = True by simp] at this

theorem rules51 : Rules 5 (sch1 5 (19 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) False := by
  have := rules_of_checks (by norm_num) ok51 cutOk_K5 checks51 (by norm_num [sch1]) (by norm_num [sch1])
    (fun pY Q t hp h0 hQ ht => by
      have := pairPay_half (σ := sch1 5 (19 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (d := 5 / 3)
        (by norm_num) hp hQ ht (by norm_num) (by
          interval_cases pY <;> norm_num [qm, sch1] at hQ ⊢ <;> linarith)
      push_cast at this ⊢; linarith)
  rwa [show (false = true) = False by simp] at this

theorem rules52 : Rules 5 (sch2 5 (7 / 5) 3 (2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) True := by
  have := rules_of_checks (by norm_num) ok52 cutOk_K5 checks52 (by norm_num [sch2]) (by norm_num)
    (fun pY Q t hp h0 hQ ht => by
      have := pairPay_half (σ := sch2 5 (7 / 5) 3 (2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)) (d := 5 / 3)
        (by norm_num) hp hQ ht (by norm_num) (by
          interval_cases pY <;> norm_num [qm, sch2] at hQ ⊢ <;> linarith)
      push_cast at this ⊢; linarith)
  rwa [show (true = true) = True by simp] at this

end StraightOdd
