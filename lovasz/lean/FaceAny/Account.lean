import FaceAny.Parts

/-! What each part gives to its blocks, and the main inequality. -/

namespace FaceAny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ}
  {Z : Finset V} {e o : ℕ}

section
variable (H : Sys τ s w n Z) (N : Normal τ e o) (hZ : ∀ z ∈ Z, N.π z = N.π s)
include H

omit H in
lemma mem_Fr {Y : N.P} : Y ∈ Fr N s ↔ sz N Y = 1 ∧ Y ≠ N.π s ∧ ∀ B ∈ big N, Y ∉ B := by simp [Fr]
omit H in
lemma mem_Sg {Y : N.P} : Y ∈ Sg N s ↔ sz N Y = 1 ∧ Y ≠ N.π s ∧ ∃ B ∈ big N, Y ∈ B := by simp [Sg]

lemma eta_pos : 0 < eta n := eta_pos' H.hn
lemma eta_mul : eta n * (n - 1) = 15 / 4 := eta_mul' H.hn
lemma eta_le : eta n ≤ 3 / 4 := eta_le' H.hn

include hZ in
lemma rho_nonneg (S : N.P) : 0 ≤ rho N w Z S :=
  div_nonneg (bP_nonneg H N S) (fP_nonneg H N S)

include hZ in
lemma rho_fP {S : N.P} (hS : S ∈ Fr N s) : rho N w Z S * fP N w Z S = bP N w Z S ∧ rho N w Z S ≤ 1 := by
  obtain ⟨h1, h2, -⟩ := (mem_Fr N).1 hS
  have h3 := (bP_single H N hZ h1 h2).2
  have h4 := bP_nonneg H N (Z := Z) S
  rcases (fP_nonneg H N (Z := Z) S).eq_or_lt with h | h
  · have h5 : bP N w Z S = 0 := by linarith
    simp [rho, h5]
  · exact ⟨div_mul_cancel₀ _ h.ne', (div_le_one h).2 h3⟩

include hZ in
/-- the triples of a free single that avoid `Z` -/
lemma free_split {S : N.P} (hS : S ∈ Fr N s) :
    fP N w Z S ≤ g0 N w Z s S + ∑ Y ∈ univ.erase (N.π s), hh N w s S Y := by
  obtain ⟨h1, h2, h3⟩ := (mem_Fr N).1 hS
  simp only [hh]
  rw [← μ_sum, fP, g0, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  by_cases h0 : nZ τ Z t = 0
  swap
  · simp [h0]
  have h4 := ct_le_sz N S t
  rw [h1] at h4
  rcases shape H N S t with h | ⟨h, h' | h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h]
  · have hA : S ∈ im N t := (ct_pos N).1 (by omega)
    obtain ⟨B, hB, hne⟩ := exists_mem_ne (by omega : 1 < (im N t).card) S
    have he : im N t = {S, B} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · rw [h', card_pair hne.symm]
    have h5 := sum_ct H.card3 N t
    rw [he, sum_pair hne.symm, h] at h5
    by_cases hs : B = N.π s
    · subst hs
      simp [h0, h, show ct N (N.π s) t = 2 by omega]
    · have h6 := single_le_sum (f := fun Y => if ct N Y t = 2 ∧ ct N S t = 1 ∧ Y ≠ N.π s then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hs, mem_univ B⟩)
      rw [ite_eq_left ⟨by omega, h, hs⟩] at h6
      rw [ite_eq_left h0]
      omega
  · obtain ⟨B, hB, hb⟩ := exists_big H N h'
    exact absurd (hb.2 ((ct_pos N).1 (by omega))) (h3 B hB)
  · omega
  · omega

include hZ in
lemma hh_sum_fP {S : N.P} (hS : S ∈ Fr N s) : ∑ Y ∈ univ.erase (N.π s), hh N w s S Y ≤ fP N w Z S := by
  obtain ⟨-, h2, -⟩ := (mem_Fr N).1 hS
  simp only [hh]
  rw [← μ_sum, fP]
  refine μ_le H.wpos fun t => ?_
  by_cases h : ∃ Y, ct N Y t = 2 ∧ ct N S t = 1 ∧ Y ≠ N.π s
  swap
  · rw [sum_eq_zero fun Y _ => ite_eq_right fun h' => h ⟨Y, h'⟩]; exact Nat.zero_le _
  obtain ⟨Y, a1, a2, a3⟩ := h
  have hne : Y ≠ S := by rintro rfl; omega
  have h4 := ct_tri H N hne a3 h2 t
  have h5 := nZ_le N hZ t
  rw [ite_eq_left (show nZ τ Z t = 0 by omega), a2, sum_eq_single_of_mem Y (mem_erase.2 ⟨a3, mem_univ _⟩)]
  · split_ifs <;> omega
  · intro Y' _ hne'
    refine ite_eq_right fun h' => ?_
    have := ct_pair H N hne' t
    omega

include hZ in
/-- free singles in total give no more than their blocked triples -/
lemma XX_sum : ∑ Y ∈ univ.erase (N.π s), XX N w Z s Y ≤ ∑ S ∈ Fr N s, bP N w Z S := by
  simp only [XX]
  rw [sum_comm]
  refine sum_le_sum fun S hS => ?_
  rw [← mul_sum, ← (rho_fP H N hZ hS).1]
  exact mul_le_mul_of_nonneg_left (hh_sum_fP H N hZ hS) (rho_nonneg H N hZ S)

lemma UP_Fr_Z (hZ : ∀ z ∈ Z, N.π z = N.π s) : Disjoint (UP N (Fr N s)) Z :=
  UP_Z N hZ fun h => ((mem_Fr N).1 h).2.1 rfl

include hZ in
lemma Fr_pp : ∑ S ∈ Fr N s, bP N w Z S ≤ pp τ w Z := by
  rw [sum_bP_UP N H]; exact sum_bl_le H (UP_Fr_Z H N hZ)

include hZ in
lemma XX_nonneg (Y : N.P) : 0 ≤ XX N w Z s Y :=
  sum_nonneg fun S _ => mul_nonneg (rho_nonneg H N hZ S) (hh_nonneg H N S Y)

include hZ in
lemma XX_pp {Y : N.P} (hY : Y ≠ N.π s) : XX N w Z s Y ≤ pp τ w Z :=
  (single_le_sum (f := fun Y => XX N w Z s Y) (fun Y _ => XX_nonneg H N hZ Y)
    (mem_erase.2 ⟨hY, mem_univ _⟩)).trans ((XX_sum H N hZ).trans (Fr_pp H N hZ))

include hZ in
lemma XX_qq {Y : N.P} (hY : Y ≠ N.π s) : XX N w Z s Y ≤ qq N w Z Y := by
  have h1 : XX N w Z s Y ≤ ∑ S ∈ Fr N s, hh N w s S Y := sum_le_sum fun S hS =>
    mul_le_of_le_one_left (hh_nonneg H N S Y) (rho_fP H N hZ hS).2
  refine h1.trans ?_
  simp only [hh]
  rw [← μ_sum, qq]
  refine μ_le H.wpos fun t => ?_
  by_cases h : ct N Y t = 2
  swap
  · rw [sum_eq_zero fun S _ => ite_eq_right fun h' => h h'.1]; exact Nat.zero_le _
  have h4 := ct_pair H N hY t
  have h5 := nZ_le N hZ t
  rw [ite_eq_left ⟨by omega, h⟩]
  have h6 := ct_sum_le H N univ t
  rw [← sum_erase_add _ _ (mem_univ Y), h] at h6
  have h7 : ∑ S ∈ Fr N s, (if ct N Y t = 2 ∧ ct N S t = 1 ∧ Y ≠ N.π s then 1 else 0) ≤
      ∑ S ∈ univ.erase Y, ct N S t := by
    rw [← sum_filter_add_sum_filter_not (Fr N s) (fun S => S = Y)]
    have : ∑ S ∈ (Fr N s).filter (fun S => S = Y),
        (if ct N Y t = 2 ∧ ct N S t = 1 ∧ Y ≠ N.π s then 1 else 0) = 0 :=
      sum_eq_zero fun S hS => ite_eq_right fun h' => by
        rw [(mem_filter.1 hS).2] at h'; omega
    rw [this, zero_add]
    refine (sum_le_sum fun S _ => ?_).trans (sum_le_sum_of_subset (f := fun S => ct N S t) fun S hS =>
      mem_erase.2 ⟨(mem_filter.1 hS).2, mem_univ _⟩)
    split_ifs <;> omega
  omega

/-! ### The three kinds of parts -/

include hZ in
lemma LL_free {S : N.P} (hS : S ∈ Fr N s) :
    -∑ Y ∈ univ.erase (N.π s), rho N w Z S * hh N w s S Y ≤ LL N w n Z s S := by
  obtain ⟨h1, h2, h3⟩ := (mem_Fr N).1 hS
  obtain ⟨r1, r2⟩ := rho_fP H N hZ hS
  have r0 := rho_nonneg H N hZ (Z := Z) S
  have h4 := free_split H N hZ hS
  have h5 := split_part H N hZ S
  have h6 : ∑ B ∈ big N, tt N w B S = 0 := sum_eq_zero fun B hB => by
    refine le_antisymm ?_ (tt_nonneg H N B S)
    refine le_of_eq ?_
    rw [tt, μ, sum_eq_zero, Nat.cast_zero, mul_zero]
    intro t _
    split_ifs with h
    · exact ct_zero N fun h' => h3 B hB (h.2 h')
    · rfl
  have h7 := qq_le H N (Z := Z) S
  have h8 : ee N w Z S = 0 := by
    rw [ee, μ, sum_eq_zero, Nat.cast_zero, mul_zero]
    exact fun t _ => ite_eq_right fun h => by have := ct_le_sz N S t; omega
  rw [h1, h6, h8] at h5
  rw [h1] at h7
  have h9 : 0 ≤ qq N w Z S := μ_nonneg H.wpos
  rw [LL, h1, ← mul_sum]
  have h10 : 0 ≤ g0 N w Z s S := μ_nonneg H.wpos
  push_cast at *
  nlinarith

include hZ in
lemma LL_single {S : N.P} (hS : S ∈ Sg N s) :
    ∑ B ∈ (big N).filter (fun B => S ∈ B), xx N w n Z B S + (be N S - 1) * bP N w Z S ≤ LL N w n Z s S := by
  obtain ⟨h1, h2, -⟩ := (mem_Sg N).1 hS
  have h5 := split_part H N hZ S
  have h7 := qq_le H N (Z := Z) S
  have h8 : ee N w Z S = 0 := by
    rw [ee, μ, sum_eq_zero, Nat.cast_zero, mul_zero]
    exact fun t _ => ite_eq_right fun h => by have := ct_le_sz N S t; omega
  have h6 : ∑ B ∈ big N, tt N w B S = ∑ B ∈ (big N).filter (fun B => S ∈ B), tt N w B S := by
    rw [sum_filter]
    refine sum_congr rfl fun B _ => ?_
    split_ifs with h
    · rfl
    rw [tt, μ, sum_eq_zero, Nat.cast_zero, mul_zero]
    intro t _
    split_ifs with h'
    · exact ct_zero N fun h3 => h (h'.2 h3)
    · rfl
  have h3 : ∑ B ∈ (big N).filter (fun B => S ∈ B), xx N w n Z B S =
      -(be N S * bP N w Z S) - ∑ B ∈ (big N).filter (fun B => S ∈ B), tt N w B S := by
    rw [sum_congr rfl fun B _ => show xx N w n Z B S = -bP N w Z S - tt N w B S by
      rw [xx, ite_eq_left h1, cc_eq H N hZ, h1]; push_cast; ring]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, be]; ring
  have h9 : 0 ≤ qq N w Z S := μ_nonneg H.wpos
  have h10 : 0 ≤ g0 N w Z s S := μ_nonneg H.wpos
  rw [h1, h6, h8] at h5
  rw [h1] at h7
  rw [LL, h1, h3]
  push_cast at *
  linarith

omit H in
/-- The inequality for a part with `k ≥ 6` points. -/
lemma big_num {n k q x t p : ℚ} (hn : 6 ≤ n) (hx : 0 ≤ x) (hq : 2 * q ≤ k * (k - 1)) (hxq : x ≤ q)
    (hxp : x ≤ p) (hp : 2 * p ≤ n * (n - 1)) (ht : 2 * q + t ≤ n * k) (hk : 6 ≤ k)
    {η : ℚ} (h1 : η * (n - 1) = 15 / 4) : 1 / 2 * t + (1 - η) * x + q ≤ n * (k - 2) := by
  have key : (1 - η) * x ≤ n * (k / 2 - 2) := by
    have h2 : (n - 1) * ((1 - η) * x) = (n - 19 / 4) * x := by linear_combination (-x) * h1
    have h3 : 2 * ((n - 19 / 4) * x) ≤ (n - 1) * (n * (k - 4)) := by
      rcases le_total k n with h | h
      · have h5 : 2 * x ≤ k * (k - 1) := by linarith
        have h6 : (n - 19 / 4) * (2 * x) ≤ (n - 19 / 4) * (k * (k - 1)) :=
          mul_le_mul_of_nonneg_left h5 (by linarith)
        have h7 : (n - 19 / 4) * (k * (k - 1)) ≤ (n - 1) * (n * (k - 4)) := by
          have h8 : 0 ≤ (n - k) * ((n - 19 / 4) * (k - 6)) :=
            mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
          nlinarith [mul_nonneg (by linarith : 0 ≤ n - k) (by linarith : 0 ≤ k - 6), sq_nonneg (n - 8)]
        linarith
      · have h5 : 2 * x ≤ n * (n - 1) := by linarith
        have h6 : (n - 19 / 4) * (2 * x) ≤ (n - 19 / 4) * (n * (n - 1)) := mul_le_mul_of_nonneg_left h5 (by linarith)
        have h7 : n * (n - 1) * (n - 19 / 4) ≤ n * (n - 1) * (k - 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
        nlinarith
    have h4 : (n - 1) * ((1 - η) * x) ≤ (n - 1) * (n * (k / 2 - 2)) := by rw [h2]; linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  linarith

omit H in
/-- the same for `3`, `4`, `5` points -/
lemma small_num {n q x t η : ℚ} (hn : 6 ≤ n) (hx : 0 ≤ x) (hxq : x ≤ q) (h1 : η * (n - 1) = 15 / 4)
    (h0 : 0 < η) (h2 : η ≤ 3 / 4) (h3 : 3 / 2 - 3 / 20 * (n - 1) ≤ η) :
    (2 * q ≤ 6 → 2 * q + t ≤ n * 3 → 1 / 6 * t + (1 - η) * x + q ≤ n) ∧
    (2 * q ≤ 12 → 2 * q + t ≤ n * 4 → 1 / 3 * t + (1 - η) * x + q ≤ n * 2) ∧
    (2 * q ≤ 20 → 2 * q + t ≤ n * 5 → 4 / 9 * t + (1 - η) * x + q ≤ n * 3) := by
  have h4 : (1 - η) * x ≤ (1 - η) * q := mul_le_mul_of_nonneg_left hxq (by linarith)
  have hq : 0 ≤ q := hx.trans hxq
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · have : (5 / 3 - η) * q ≤ (5 / 3 - η) * 3 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · have : (4 / 3 - η) * q ≤ (4 / 3 - η) * 6 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · have : (10 / 9 - η) * q ≤ (10 / 9 - η) * 10 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

include hZ in
lemma LL_big {Y : N.P} (hY : Y ≠ N.π s) (hk : 2 ≤ sz N Y) :
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), xx N w n Z B Y + (1 - eta n) * XX N w Z s Y ≤ LL N w n Z s Y := by
  have h5 := split_part H N hZ Y
  have h7 := qq_le H N (Z := Z) Y
  have h9 : 0 ≤ gg N w Z Y := μ_nonneg H.wpos
  have h10 : 0 ≤ g0 N w Z s Y := μ_nonneg H.wpos
  have h11 : 0 ≤ ee N w Z Y := μ_nonneg H.wpos
  have h12 := bP_nonneg H N (Z := Z) Y
  have x1 := XX_nonneg H N hZ (Z := Z) Y
  have x2 := XX_qq H N hZ hY
  have x3 := XX_pp H N hZ hY
  have x4 := pp_le H
  have e1 := eta_mul H
  have e2 := eta_pos H
  have e3 := eta_le H
  have hn := H.hn
  have e4 : 3 / 2 - 3 / 20 * (n - 1) ≤ eta n := by have := eta_tan hn (1 / 5); linarith
  have h6 : ∑ B ∈ (big N).filter (fun B => Y ∈ B), tt N w B Y ≤ ∑ B ∈ big N, tt N w B Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun B _ _ => tt_nonneg H N B Y
  have ex : 0 ≤ eta n * XX N w Z s Y := mul_nonneg e2.le x1
  rw [LL]
  rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ sz N Y = 4 ∨ sz N Y = 5 ∨
    6 ≤ sz N Y) with h | h | h | h | h
  · -- a pair
    have h8 : ee N w Z Y = 0 := by
      rw [ee, μ, sum_eq_zero, Nat.cast_zero, mul_zero]
      exact fun t _ => ite_eq_right fun h => by have := ct_le_sz N Y t; omega
    have h13 := bP_le H N hZ hY
    rw [sum_congr rfl fun B _ => show xx N w n Z B Y = eta n - 2 by rw [xx]; simp [h], sum_const, nsmul_eq_mul]
    rw [h] at h5 h7 h13 ⊢
    push_cast at *
    rcases ((big N).filter fun B => Y ∈ B).eq_empty_or_nonempty with h0 | h0
    · have h14 : ∑ B ∈ big N, tt N w B Y = 0 := sum_eq_zero fun B hB => by
        rw [tt, μ, sum_eq_zero, Nat.cast_zero, mul_zero]
        intro t _
        split_ifs with h'
        · refine ct_zero N fun h3 => ?_
          have : B ∈ (big N).filter fun B => Y ∈ B := mem_filter.2 ⟨hB, h'.2 h3⟩
          rw [h0] at this; exact absurd this (notMem_empty _)
        · rfl
      rw [h0, card_empty]
      push_cast
      linarith
    · have : (1 : ℚ) ≤ ((big N).filter fun B => Y ∈ B).card := by exact_mod_cast card_pos.2 h0
      nlinarith [mul_nonneg (sub_nonneg.2 this) (by linarith : 0 ≤ 2 - eta n),
        mul_nonneg (by linarith : 0 ≤ 1 - eta n) (by linarith : 0 ≤ 1 - XX N w Z s Y)]
  all_goals
    rw [sum_congr rfl fun B _ => show xx N w n Z B Y = sh (sz N Y) * tt N w B Y by
      rw [xx, ite_eq_right (by omega), ite_eq_right (by omega)], ← mul_sum]
  · rw [h] at h5 h7 ⊢
    have : sh 3 = 1 / 6 := by simp [sh]
    rw [this]; push_cast at *
    have := (small_num (t := ∑ B ∈ (big N).filter (fun B => Y ∈ B), tt N w B Y) hn x1 x2 e1 e2 e3 e4).1
      (by linarith) (by linarith)
    linarith
  · rw [h] at h5 h7 ⊢
    have : sh 4 = 1 / 3 := by simp [sh]
    rw [this]; push_cast at *
    have := (small_num (t := ∑ B ∈ (big N).filter (fun B => Y ∈ B), tt N w B Y) hn x1 x2 e1 e2 e3 e4).2.1
      (by linarith) (by linarith)
    linarith
  · rw [h] at h5 h7 ⊢
    have : sh 5 = 4 / 9 := by simp [sh]
    rw [this]; push_cast at *
    have := (small_num (t := ∑ B ∈ (big N).filter (fun B => Y ∈ B), tt N w B Y) hn x1 x2 e1 e2 e3 e4).2.2
      (by linarith) (by linarith)
    linarith
  · have : sh (sz N Y) = 1 / 2 := by
      rw [sh, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have h' : (6 : ℚ) ≤ sz N Y := by exact_mod_cast h
    rw [this]
    have := big_num hn x1 (by linarith) x2 x3 x4
      (t := ∑ B ∈ (big N).filter (fun B => Y ∈ B), tt N w B Y) (by linarith) h' e1
    linarith

end

section
variable (H : Sys τ s w n Z) (N : Normal τ e o) (hZ : ∀ z ∈ Z, N.π z = N.π s) {Δ : ℚ} (hc : Slack N w n Z s Δ)
include H hZ hc

/-- **The main inequality.** -/
lemma main_ineq : 2 * n + ∑ B ∈ big N, val N w n Z s B + ∑ Y ∈ Sg N s, (be N Y - 1) * bP N w Z Y ≤
    eta n * ∑ S ∈ Fr N s, bP N w Z S + Δ := by
  have h1 := base H N hZ hc
  have h2 : ∑ B ∈ big N, val N w n Z s B = n * ∑ B ∈ big N, (wt B.card : ℚ) +
      ∑ Y ∈ univ.erase (N.π s), ∑ B ∈ (big N).filter (fun B => Y ∈ B), xx N w n Z B Y +
        ∑ B ∈ big N, ta N w Z s B := by
    simp only [val]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
    congr 2
    rw [sum_comm' (t' := univ.erase (N.π s)) (s' := fun Y => (big N).filter fun B => Y ∈ B)]
    intro B Y; simp only [mem_erase, mem_filter, mem_univ, and_true]; tauto
  -- split the parts into three classes
  let F := Fr N s
  let G := Sg N s
  let O : Finset N.P := univ.filter fun Y => 2 ≤ sz N Y ∧ Y ≠ N.π s
  have hU : univ.erase (N.π s) = (F ∪ G) ∪ O := by
    ext Y
    have := sz_pos N Y
    simp only [F, G, O, mem_union, mem_Fr, mem_Sg, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h
      by_cases h3 : 2 ≤ sz N Y
      · exact Or.inr ⟨h3, h⟩
      · by_cases h4 : ∃ B ∈ big N, Y ∈ B
        · exact Or.inl (Or.inr ⟨by omega, h, h4⟩)
        · push Not at h4; exact Or.inl (Or.inl ⟨by omega, h, h4⟩)
    · tauto
  have hd1 : Disjoint F G := disjoint_left.2 fun Y h h' => by
    obtain ⟨B, hB, h3⟩ := ((mem_Sg N).1 h').2.2
    exact ((mem_Fr N).1 h).2.2 B hB h3
  have hd2 : Disjoint (F ∪ G) O := disjoint_left.2 fun Y h h' => by
    have h3 := (mem_filter.1 h').2.1
    rcases mem_union.1 h with h | h
    · have := ((mem_Fr N).1 h).1; omega
    · have := ((mem_Sg N).1 h).1; omega
  have key : ∀ f : N.P → ℚ, ∑ Y ∈ univ.erase (N.π s), f Y = ∑ Y ∈ F, f Y + ∑ Y ∈ G, f Y + ∑ Y ∈ O, f Y :=
    fun f => by rw [hU, sum_union hd2, sum_union hd1]
  have hXF : ∀ Y ∈ F ∪ G, XX N w Z s Y = 0 := by
    intro Y hY
    have h3 : sz N Y = 1 := by
      rcases mem_union.1 hY with h | h
      · exact ((mem_Fr N).1 h).1
      · exact ((mem_Sg N).1 h).1
    refine sum_eq_zero fun S _ => ?_
    rw [hh, μ, sum_eq_zero, Nat.cast_zero, mul_zero, mul_zero]
    exact fun t _ => ite_eq_right fun h => by have := ct_le_sz N Y t; omega
  have a1 : ∑ Y ∈ F, LL N w n Z s Y ≥ -∑ Y ∈ O, XX N w Z s Y := by
    have := sum_le_sum fun S hS => LL_free H N hZ (S := S) hS
    refine le_trans (le_of_eq ?_) this
    rw [sum_neg_distrib, sum_comm, key]
    have e : ∀ Y, ∑ S ∈ Fr N s, rho N w Z S * hh N w s S Y = XX N w Z s Y := fun _ => rfl
    simp only [e]
    rw [sum_eq_zero fun Y hY => hXF Y (mem_union_left _ hY),
      sum_eq_zero fun Y hY => hXF Y (mem_union_right _ hY)]
    ring
  have a2 := sum_le_sum fun S hS => LL_single H N hZ (S := S) hS
  have a3 : ∑ Y ∈ O, _ ≤ _ := sum_le_sum fun Y hY => LL_big H N hZ (mem_filter.1 hY).2.2 (mem_filter.1 hY).2.1
  have a4 : ∑ Y ∈ F, ∑ B ∈ (big N).filter (fun B => Y ∈ B), xx N w n Z B Y = 0 := sum_eq_zero fun Y hY =>
    sum_eq_zero fun B hB => absurd (mem_filter.1 hB).2 (((mem_Fr N).1 hY).2.2 B (mem_filter.1 hB).1)
  have a5 := XX_sum H N hZ
  rw [key, sum_eq_zero fun Y hY => hXF Y (mem_union_left _ hY),
      sum_eq_zero fun Y hY => hXF Y (mem_union_right _ hY)] at a5
  rw [key, a4] at h2
  rw [key] at h1
  rw [sum_add_distrib] at a2 a3
  rw [← mul_sum] at a3
  have a6 := mul_le_mul_of_nonneg_left a5 (eta_pos H).le
  change _ ≤ ∑ Y ∈ G, _ at a2
  change _ + ∑ Y ∈ G, _ ≤ _
  rw [h2]
  linarith

/-- the singles in no block of a family -/
noncomputable def out (N : Normal τ e o) (s : V) (𝓡 : Finset (Finset N.P)) : Finset N.P :=
  univ.filter fun Y => sz N Y = 1 ∧ Y ≠ N.π s ∧ ∀ B ∈ 𝓡, Y ∉ B

/-- **The main inequality, with the pay of the special part.** If every block outside a family `𝓡`
lacks at most `θ·bl` of its singles, then only the singles outside `𝓡` are paid by the special part. -/
lemma main_out (𝓡 : Finset (Finset N.P)) (h𝓡 : 𝓡 ⊆ big N) (h : ∀ B ∈ big N, B ∉ 𝓡 →
    0 ≤ val N w n Z s B + eta n * ∑ Y ∈ B.filter (fun Y => sz N Y = 1 ∧ Y ≠ N.π s), bP N w Z Y) :
    2 * n + ∑ B ∈ 𝓡, val N w n Z s B ≤ eta n * ∑ Y ∈ out N s 𝓡, bP N w Z Y + Δ := by
  have M := main_ineq H N hZ hc
  have e2 := eta_pos H
  have e3 := eta_le H
  rw [← sum_sdiff h𝓡] at M
  have h1 : 0 ≤ ∑ B ∈ big N \ 𝓡, (val N w n Z s B +
      eta n * ∑ Y ∈ B.filter (fun Y => sz N Y = 1 ∧ Y ≠ N.π s), bP N w Z Y) :=
    sum_nonneg fun B hB => h B (mem_sdiff.1 hB).1 (mem_sdiff.1 hB).2
  rw [sum_add_distrib, ← mul_sum] at h1
  let mu : N.P → ℕ := fun Y => ((big N \ 𝓡).filter fun B => Y ∈ B).card
  have h2 : ∑ B ∈ big N \ 𝓡, ∑ Y ∈ B.filter (fun Y => sz N Y = 1 ∧ Y ≠ N.π s), bP N w Z Y =
      ∑ Y ∈ Sg N s, mu Y * bP N w Z Y := by
    rw [sum_comm' (t' := Sg N s) (s' := fun Y => (big N \ 𝓡).filter fun B => Y ∈ B)]
    · exact sum_congr rfl fun Y _ => by rw [sum_const, nsmul_eq_mul]
    · intro B Y
      simp only [mem_filter, mem_Sg, mem_sdiff]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4, B, h1.1, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4, -⟩; exact ⟨h1, h2, h3, h4⟩
  rw [h2] at h1
  have h3 : eta n * ∑ Y ∈ Sg N s, mu Y * bP N w Z Y - ∑ Y ∈ Sg N s, (be N Y - 1) * bP N w Z Y ≤
      eta n * ∑ Y ∈ (Sg N s).filter (fun Y => ∀ B ∈ 𝓡, Y ∉ B), bP N w Z Y := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_filter]
    refine sum_le_sum fun Y hY => ?_
    have b0 := bP_nonneg H N (Z := Z) Y
    obtain ⟨-, -, B, hB, hYB⟩ := (mem_Sg N).1 hY
    have b1 : 1 ≤ be N Y := card_pos.2 ⟨B, mem_filter.2 ⟨hB, hYB⟩⟩
    have hsub : (big N \ 𝓡).filter (fun B => Y ∈ B) ⊆ (big N).filter fun B => Y ∈ B :=
      filter_subset_filter _ sdiff_subset
    split_ifs with h'
    · have b2 : (mu Y : ℚ) ≤ be N Y := by exact_mod_cast card_le_card hsub
      have b1' : (1 : ℚ) ≤ be N Y := by exact_mod_cast b1
      have : eta n * mu Y - (be N Y - 1) ≤ eta n := by nlinarith
      nlinarith
    · push Not at h'
      obtain ⟨C, hC, hYC⟩ := h'
      have b2 : mu Y < be N Y := card_lt_card ((ssubset_iff_of_subset hsub).2
        ⟨C, mem_filter.2 ⟨h𝓡 hC, hYC⟩, fun h => (mem_sdiff.1 (mem_filter.1 h).1).2 hC⟩)
      have b2' : (mu Y : ℚ) + 1 ≤ be N Y := by exact_mod_cast b2
      have b3 : (0 : ℚ) ≤ mu Y := Nat.cast_nonneg _
      have : eta n * mu Y - (be N Y - 1) ≤ 0 := by nlinarith
      nlinarith
  have hd : Disjoint (Fr N s) ((Sg N s).filter fun Y => ∀ B ∈ 𝓡, Y ∉ B) := disjoint_left.2 fun Y h h' => by
    obtain ⟨-, -, B, hB, hYB⟩ := (mem_Sg N).1 (mem_filter.1 h').1
    exact ((mem_Fr N).1 h).2.2 B hB hYB
  have h4 : ∑ S ∈ Fr N s, bP N w Z S + ∑ Y ∈ (Sg N s).filter (fun Y => ∀ B ∈ 𝓡, Y ∉ B), bP N w Z Y ≤
      ∑ Y ∈ out N s 𝓡, bP N w Z Y := by
    rw [← sum_union hd]
    refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun Y _ _ => bP_nonneg H N Y
    rcases mem_union.1 hY with h | h
    · obtain ⟨h1, h2, h3⟩ := (mem_Fr N).1 h
      exact mem_filter.2 ⟨mem_univ _, h1, h2, fun B hB => h3 B (h𝓡 hB)⟩
    · obtain ⟨h, h3⟩ := mem_filter.1 h
      obtain ⟨h1, h2, -⟩ := (mem_Sg N).1 h
      exact mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩
  have := mul_le_mul_of_nonneg_left h4 e2.le
  linarith

end

end FaceAny
