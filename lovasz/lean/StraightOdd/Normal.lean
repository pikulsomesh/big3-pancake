import StraightOdd.Scheme

/-! A normal form with constant 2 has only parts with one vertex (`SHORT_ABAC.md`, sections 5 and 7). -/

namespace StraightOdd

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Straight.Count (two_q_le ct_le_sz' split_parts' kk pp tt gX pp_le cT_zero tt_eq sing sz_one_inj
  pair_sum erase_sum)
open ExplodeSharp (pw)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

section
variable (H : SysO τ w n u) (N : Normal τ 2)

include H

lemma sum_pp : ∑ Y : N.P, pp N w Y = n := by
  rw [← pw_fb, ← H.two]; congr 1; ext x; simp [fb]

/-- If all blocks are paid, then the losses are large. -/
lemma losses (σ : Scheme n) (R : Rules n σ (∃ Y : N.P, 3 ≤ sz N Y ∧ n < 2 * pp N w Y))
    (hN : ¬ Function.Injective N.π) : 2 * n + ∑ Y, un N σ w u Y ≤ ∑ Y, lo N σ w Y := by
  obtain ⟨x, hx, h⟩ := paid H N σ
  have hall : ∀ B ∈ big N, ¬ ∀ v, N.π v ∈ B ∧ sz N (N.π v) = 1 := fun B _ h =>
    hN fun x y hxy => (sz_one_inj N (h y).2 hxy)
  have h1 : ∑ B ∈ big N, (n : ℚ) * (B.card - wt B.card) ≤ ∑ B ∈ big N, ∑ Y ∈ B, x Y B :=
    sum_le_sum fun B hB => block_paid H N σ R hB (fun Y => x Y B) (fun Y _ => hx Y B) (hall B hB)
  rw [← mul_sum, sum_sub_distrib] at h1
  push_cast at h
  linarith

/-- No part is big. -/
lemma normal_small {g : ℚ} (h5 : 5 ≤ n) (hodd : n % 2 = 1) (g1 : 1 ≤ g) (g2 : g < 2)
    (R : Rules n (sch1 n g h5 hodd g1 g2.le) False) (hb : ¬ ∃ Y : N.P, 3 ≤ sz N Y ∧ n < 2 * pp N w Y) :
    Function.Injective N.π := by
  by_contra hN
  set σ := sch1 n g h5 hodd g1 g2.le with hσ
  have h := losses H N σ (by rwa [eq_false hb]) hN
  have h0 : 0 ≤ ∑ Y, un N σ w u Y := sum_nonneg fun Y _ => un_nonneg H N σ Y
  have h1 : ∀ Y, lo N σ w Y ≤ 2 * pp N w Y ∧ (pp N w Y % 2 = 1 → lo N σ w Y < 2 * pp N w Y) := by
    intro Y
    have hp := pp_le (w := w) N Y
    have hz := sz_pos N Y
    have hb' : 3 ≤ sz N Y → 2 * pp N w Y ≤ n := fun h => by
      by_contra h'; exact hb ⟨Y, h, by omega⟩
    have hp0 : (0 : ℚ) ≤ pp N w Y := by positivity
    have e1 : σ.γ = g := rfl
    have e2 : ∀ p, σ.pr p = if p = 2 then 4 else g * p := fun _ => rfl
    have e3 : ∀ s p, σ.ls s p = 19 / 10 * p := fun _ _ => rfl
    unfold lo
    rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
    · rw [ite_eq_left h]
      rw [h] at hp
      rcases (by omega : pp N w Y = 0 ∨ pp N w Y = 1) with h' | h' <;> rw [h'] <;> norm_num [e1]
      exact ⟨g2.le, g2⟩
    · rw [ite_eq_right (by omega), ite_eq_left h, e2]
      rw [h] at hp
      rcases (by omega : pp N w Y = 0 ∨ pp N w Y = 1 ∨ pp N w Y = 2) with h' | h' | h' <;> rw [h'] <;> norm_num
      exact ⟨g2.le, g2⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (hb' h), e3]
      refine ⟨by linarith, fun h' => ?_⟩
      have : (1 : ℚ) ≤ pp N w Y := by exact_mod_cast (by omega : 1 ≤ pp N w Y)
      linarith
  have h2 := sum_pp H N
  have h3 : ∃ Y, pp N w Y % 2 = 1 := by
    by_contra h3; push Not at h3
    have : 2 ∣ ∑ Y : N.P, pp N w Y := dvd_sum fun Y _ => by have := h3 Y; omega
    omega
  obtain ⟨Y, hY⟩ := h3
  have h4 : ∑ Y, lo N σ w Y < ∑ Y : N.P, (2 * pp N w Y : ℚ) :=
    sum_lt_sum (fun Y _ => (h1 Y).1) ⟨Y, mem_univ _, (h1 Y).2 hY⟩
  rw [← mul_sum] at h4
  have h5 : (∑ Y : N.P, (pp N w Y : ℚ)) = n := by exact_mod_cast h2
  rw [h5] at h4
  linarith

/-- What the symmetry gives for the two parts of the exceptional case. -/
lemma two_parts {Y₁ Y₂ : N.P} (hne : Y₁ ≠ Y₂) (hp : pp N w Y₁ + pp N w Y₂ = n)
    (h2 : 2 * pp N w Y₂ = n + 1) (hs : sz N Y₂ = pp N w Y₂)
    (hsym : ∑ x ∈ univ.filter (fun x => w x = 2), ∑ y ∈ (univ.filter fun x => w x = 2).erase x,
      ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card - 2 * u) ≤
        3 * (univ.filter fun t => ∀ x ∈ τ t, w x = 2).card) :
    ((n : ℚ) * n - 1) / 2 ≤ 3 * (cE N Y₁ / u + cL N Y₁ / u) + 4 * (cL N Y₂ / u) + tt N Y₂ / u := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  obtain ⟨a2, -, b2⟩ := part_X H N Y₂
  have hdis : Disjoint (univ.filter fun x => N.π x = Y₁ ∧ w x = 2) (univ.filter fun x => N.π x = Y₂ ∧ w x = 2) := by
    rw [disjoint_left]; intro x h1 h2
    exact hne ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)
  have hW : (univ.filter fun x => w x = 2).card = n := H.two
  have hv := heavy_le H N hne (f := 0) (by rw [hW]; omega)
  have k2 := pairs_ge H N Y₂
  rw [erase_sum] at hsym
  have k3 : ∑ x ∈ (univ.filter fun x => N.π x = Y₂ ∧ w x = 2).offDiag,
      ((univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u) ≤
      3 * (univ.filter fun t => ∀ x ∈ τ t, w x = 2).card := by
    refine le_trans (sum_le_sum_of_subset (offDiag_mono ?_)) hsym
    exact fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
  have k3' : ((∑ x ∈ (univ.filter fun x => N.π x = Y₂ ∧ w x = 2).offDiag,
      ((univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u) : ℕ) : ℚ) ≤
      3 * ((univ.filter fun t => ∀ x ∈ τ t, w x = 2).card : ℚ) := by exact_mod_cast k3
  have k4 := le_trans k2 k3'
  rw [← le_div_iff₀ hu, mul_div_assoc] at k4
  have k5 := le_trans k4 (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℚ) ≤ 3))
  rw [hs] at a2 b2 k5
  have e : (pp N w Y₂ : ℚ) = (n + 1) / 2 := by
    have : (2 * pp N w Y₂ : ℚ) = n + 1 := by exact_mod_cast h2
    linarith
  rw [e] at a2 b2 k5
  push_cast at a2 b2 k5
  have : (0 : ℚ) ≤ cE N Y₂ / u := by positivity
  nlinarith

/-- There is a big part. -/
lemma normal_big {g b θ : ℚ} (h5 : 5 ≤ n) (hodd : n % 2 = 1) (g1 : 1 ≤ g) (g2 : g ≤ 2) (b0 : 0 ≤ b)
    (t0 : 0 ≤ θ) (t1 : θ ≤ 1 / 2)
    (hp : (7 ≤ n ∧ g = 1 ∧ b = 2 ∧ θ ≤ 3 / 10) ∨ (n = 5 ∧ g = 149 / 100 ∧ b = 3 ∧ θ ≤ 2 / 5))
    (R : Rules n (sch2 n g b θ h5 hodd g1 g2 b0 t0 t1) True)
    (hb : ∃ Y : N.P, 3 ≤ sz N Y ∧ n < 2 * pp N w Y)
    (hsym : ∑ x ∈ univ.filter (fun x => w x = 2), ∑ y ∈ (univ.filter fun x => w x = 2).erase x,
      ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card - 2 * u) ≤
        3 * (univ.filter fun t => ∀ x ∈ τ t, w x = 2).card) :
    Function.Injective N.π := by
  by_contra hN
  set σ := sch2 n g b θ h5 hodd g1 g2 b0 t0 t1 with hσ
  have hLoss := losses H N σ (by rwa [eq_true hb]) hN
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (5 : ℚ) ≤ n := by exact_mod_cast h5
  obtain ⟨Y₂, hz₂, hp₂⟩ := hb
  have hs := sum_pp H N
  have hp₂' : (n : ℚ) + 1 ≤ 2 * pp N w Y₂ := by exact_mod_cast hp₂
  have e1 : σ.γ = g := rfl
  have e2 : ∀ p, σ.pr p = if p = 2 then b else g * p := fun _ => rfl
  have e3 : ∀ s p, σ.ls s p = if 2 * p + 1 = n ∧ s ≤ 2 then (n + 3 : ℚ) / 2 - (if s = 0 then 0 else 1) else g * p :=
    fun _ _ => rfl
  have e4 : σ.θ = θ := rfl
  have hL : ∀ Y, (0 : ℚ) ≤ cL N Y / u := fun Y => by positivity
  have hE : ∀ Y, (0 : ℚ) ≤ cE N Y / u := fun Y => by positivity
  have hT : ∀ Y, (0 : ℚ) ≤ tt N Y / u := fun Y => by positivity
  have hrest : ∑ Y ∈ univ.erase Y₂, pp N w Y + pp N w Y₂ = n := by
    rw [sum_erase_add _ _ (mem_univ _), hs]
  -- a bound `ρ` for what is not used
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℚ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ((7 ≤ n ∧ ρ = 1 ∧ θ ≤ 3 / 10) ∨ (n = 5 ∧ ρ = 0 ∧ θ ≤ 2 / 5)) := by
    rcases hp with h | h
    · exact ⟨1, by norm_num, by norm_num, Or.inl ⟨h.1, rfl, h.2.2.2⟩⟩
    · exact ⟨0, by norm_num, by norm_num, Or.inr ⟨h.1, rfl, h.2.2.2⟩⟩
  have hgn : g * (n - 1) < n + 1 := by
    rcases hp with ⟨h1, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · linarith
    · norm_num
  have h1 : ∀ Y, Y ≠ Y₂ → lo N σ w Y ≤ g * pp N w Y ∨ (2 * pp N w Y + 1 = n ∧ lo N σ w Y ≤ (n + 1) / 2 + ρ ∧
      (un N σ w u Y ≤ ρ → 3 * (cE N Y / u + cL N Y / u : ℚ) ≤ 3)) := by
    intro Y hY
    have hp' := pp_le (w := w) N Y
    have hz := sz_pos N Y
    have hb' : 2 * pp N w Y + 1 ≤ n := by
      have := single_le_sum (f := pp N w) (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hY, mem_univ Y⟩)
      omega
    have hp0 : (0 : ℚ) ≤ pp N w Y := by positivity
    rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
    · left
      unfold lo
      rw [ite_eq_left h]
      rw [h] at hp'
      rcases (by omega : pp N w Y = 0 ∨ pp N w Y = 1) with h' | h' <;> rw [h'] <;> norm_num [e1]
    · have hlo : lo N σ w Y = if pp N w Y = 2 then b else g * pp N w Y := by
        unfold lo; rw [ite_eq_right (by omega), ite_eq_left h, e2]
      rw [hlo]
      by_cases h2 : pp N w Y = 2
      · rcases hp with ⟨h3, rfl, rfl, -⟩ | ⟨h3, rfl, rfl, -⟩
        · left; rw [h2]; norm_num
        · right
          have hρ' : ρ = 0 := by
            rcases hρ with h | h
            · omega
            · exact h.2.1
          refine ⟨by omega, by rw [h2, h3, hρ']; norm_num, fun h4 => ?_⟩
          have he : cE N Y = 0 :=
            sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
          obtain ⟨-, -, -, h5, -⟩ := two_nums H N ∅ h
          rw [h2] at h5
          norm_num [qm] at h5
          rw [un, ite_eq_right (by omega), ite_eq_left h, e2, h2, hρ'] at h4
          have h6 := (le_max_right _ _).trans h4
          have h7 : max 0 (cQ N Y / u - (if (2 : ℕ) = 2 then (3 : ℚ) else 149 / 100 * (2 : ℕ))) ≤ 1 :=
            max_le (by norm_num) (by norm_num; linarith)
          rw [he, Nat.cast_zero, zero_div]; linarith
      · left; rw [ite_eq_right h2]
    · have hlo : lo N σ w Y = σ.ls (ss N w Y) (pp N w Y) := by
        unfold lo; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      by_cases h2 : 2 * pp N w Y + 1 = n ∧ ss N w Y ≤ 2
      · right
        have h3 : ss N w Y = 0 → 7 ≤ n := by unfold ss; omega
        have hl : lo N σ w Y = (n + 3) / 2 - (if ss N w Y = 0 then 0 else 1) := by
          rw [hlo, e3, ite_eq_left h2]
        have hlow : lowA n (ss N w Y) (pp N w Y) = (n + 3) / 2 - (if ss N w Y = 0 then 0 else 1) := by
          have : (n : ℚ) = 2 * pp N w Y + 1 := by exact_mod_cast h2.1.symm
          unfold lowA
          rcases (by omega : ss N w Y = 0 ∨ ss N w Y = 1 ∨ ss N w Y = 2) with h' | h' | h' <;> rw [h', this] <;>
            norm_num <;> ring
        refine ⟨h2.1, ?_, fun h4 => ?_⟩
        · rw [hl]
          rcases hρ with h' | h'
          · rw [h'.2.1]; split_ifs <;> linarith
          · rw [h'.2.1, ite_eq_right (by omega)]; linarith
        · rw [un, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at h4
          obtain ⟨-, k2⟩ := many_X H N Y
          have := hL Y; have := hE Y
          rw [hl, ← hlow] at h4
          rcases min_le_iff.1 h4 with h' | h' <;> linarith
      · left; rw [hlo, e3, ite_eq_right h2]
  have hlo₂ : lo N σ w Y₂ = max 0 (capA n (ss N w Y₂) (pp N w Y₂)) := by
    unfold lo; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hcap : lo N σ w Y₂ ≤ 2 * n - pp N w Y₂ := by
    rw [hlo₂, capA]
    have : (pp N w Y₂ : ℚ) ≤ n := by exact_mod_cast (by omega : pp N w Y₂ ≤ n)
    have : (0 : ℚ) ≤ n * ss N w Y₂ := by positivity
    exact max_le (by linarith) (by linarith)
  have hsplit : ∑ Y, lo N σ w Y = ∑ Y ∈ univ.erase Y₂, lo N σ w Y + lo N σ w Y₂ :=
    (sum_erase_add _ _ (mem_univ _)).symm
  have hun0 : ∀ Y, 0 ≤ un N σ w u Y := un_nonneg H N σ
  have hrest' : (∑ Y ∈ univ.erase Y₂, (pp N w Y : ℚ)) + pp N w Y₂ = n := by exact_mod_cast hrest
  by_cases hex : ∃ Y, Y ≠ Y₂ ∧ ¬ lo N σ w Y ≤ g * pp N w Y
  swap
  · push Not at hex
    have h3 : ∑ Y ∈ univ.erase Y₂, lo N σ w Y ≤ ∑ Y ∈ univ.erase Y₂, g * (pp N w Y : ℚ) :=
      sum_le_sum fun Y hY => hex Y (ne_of_mem_erase hY)
    rw [← mul_sum] at h3
    have h4 := sum_nonneg fun Y (_ : Y ∈ (univ : Finset N.P)) => hun0 Y
    have h5 : ∑ Y ∈ univ.erase Y₂, (pp N w Y : ℚ) ≤ (n - 1) / 2 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℚ) ≤ g)
    linarith
  obtain ⟨Y₁, hne, h2⟩ := hex
  obtain ⟨a1, a2, a3⟩ := (h1 Y₁ hne).resolve_left h2
  have hY₁ : Y₁ ∈ univ.erase Y₂ := mem_erase.2 ⟨hne, mem_univ _⟩
  have hpp : pp N w Y₁ + pp N w Y₂ = n := by
    have := single_le_sum (f := pp N w) (fun _ _ => Nat.zero_le _) hY₁
    omega
  have hz0 : ∑ Y ∈ (univ.erase Y₂).erase Y₁, lo N σ w Y ≤ 0 := by
    have h3 : ∑ Y ∈ (univ.erase Y₂).erase Y₁, pp N w Y = 0 := by
      have := sum_erase_add (univ.erase Y₂) (pp N w) hY₁
      omega
    refine sum_nonpos fun Y hY => ?_
    have h4 := (sum_eq_zero_iff.1 h3) Y hY
    rcases h1 Y (ne_of_mem_erase (mem_of_mem_erase hY)) with h5 | h5
    · rw [h4] at h5; simpa using h5
    · omega
  have hsplit2 := sum_erase_add (univ.erase Y₂) (lo N σ w) hY₁
  have hp₂q : (pp N w Y₂ : ℚ) = (n + 1) / 2 := by
    have : (2 * pp N w Y₂ : ℚ) = n + 1 := by exact_mod_cast (by omega : 2 * pp N w Y₂ = n + 1)
    linarith
  have hun2 : un N σ w u Y₁ + un N σ w u Y₂ ≤ ∑ Y, un N σ w u Y := by
    rw [← sum_pair hne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Y _ _ => hun0 Y
  have hu1 := hun0 Y₁
  have hu2 := hun0 Y₂
  have hs2 : ss N w Y₂ = 0 := by
    by_contra h3
    have h4 : (1 : ℚ) ≤ ss N w Y₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h3
    have : lo N σ w Y₂ ≤ 2 * n - n / 2 - pp N w Y₂ := by
      rw [hlo₂, capA]
      exact max_le (by rw [hp₂q]; linarith) (by nlinarith)
    linarith
  have hT2 := hT Y₂
  have hL2 := hL Y₂
  have hE2 := hE Y₂
  have hunY : un N σ w u Y₂ = (1 / 2 - θ) * (tt N Y₂ / u) + 3 / 2 * (cL N Y₂ / u + cE N Y₂ / u) := by
    rw [un, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e4]
  have hu1' : un N σ w u Y₁ ≤ ρ := by linarith
  have hu2' : un N σ w u Y₂ ≤ ρ := by linarith
  have a4 := a3 hu1'
  have h9 := two_parts H N hne hpp (by omega) (by have := pp_le (w := w) N Y₂; unfold ss at hs2; omega) hsym
  rw [hunY] at hu2'
  have ht : (tt N Y₂ / u : ℚ) ≤ 5 * ρ := by
    have h10 : (1 / 2 - θ) * (tt N Y₂ / u) ≤ ρ := by linarith
    rcases hρ with h' | h'
    · rw [h'.2.1] at h10 ⊢
      have := mul_le_mul_of_nonneg_right (by linarith : 1 / 5 ≤ 1 / 2 - θ) hT2
      linarith
    · rw [h'.2.1] at h10 ⊢
      have := mul_le_mul_of_nonneg_right (by linarith : 1 / 10 ≤ 1 / 2 - θ) hT2
      linarith
  have ht' : 0 ≤ (1 / 2 - θ) * (tt N Y₂ / u) := mul_nonneg (by linarith) hT2
  nlinarith

/-- **Lemma 3, general form.** -/
theorem normal_of {g g' b θ : ℚ} (h5 : 5 ≤ n) (hodd : n % 2 = 1) (g1 : 1 ≤ g) (g2 : g < 2)
    (R : Rules n (sch1 n g h5 hodd g1 g2.le) False) (g1' : 1 ≤ g') (g2' : g' ≤ 2) (b0 : 0 ≤ b)
    (t0 : 0 ≤ θ) (t1 : θ ≤ 1 / 2)
    (hp : (7 ≤ n ∧ g' = 1 ∧ b = 2 ∧ θ ≤ 3 / 10) ∨ (n = 5 ∧ g' = 149 / 100 ∧ b = 3 ∧ θ ≤ 2 / 5))
    (R' : Rules n (sch2 n g' b θ h5 hodd g1' g2' b0 t0 t1) True)
    (hsym : ∑ x ∈ univ.filter (fun x => w x = 2), ∑ y ∈ (univ.filter fun x => w x = 2).erase x,
      ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card - 2 * u) ≤
        3 * (univ.filter fun t => ∀ x ∈ τ t, w x = 2).card) :
    Function.Injective N.π := by
  by_cases hb : ∃ Y : N.P, 3 ≤ sz N Y ∧ n < 2 * pp N w Y
  · exact normal_big H N h5 hodd g1' g2' b0 t0 t1 hp R' hb hsym
  · exact normal_small H N h5 hodd g1 g2 R hb

end

end StraightOdd
