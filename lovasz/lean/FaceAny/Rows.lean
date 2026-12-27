import FaceAny.Blocks

/-! The value of a block, by its shape (`lovasz/FACE_SMALL.md`, section 4). -/

namespace FaceAny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ)
open Classical

/-! ### Numerical facts -/

section Num
variable {n b C I t θ : ℚ}

/-- a concave function of `b` is at least the smaller of its values at the ends -/
lemma conc {p α : ℚ} (h1 : p ≤ b) (h2 : p + b + α ≤ n) : p * (n - α - p) ≤ b * (n - α - b) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℚ) ≤ n - α - p - b)]

section small
variable (hn : 6 ≤ n) (e1 : θ * (n - 1) = 15 / 4) (e3 : θ ≤ 3 / 4) (e4 : 3 / 2 - 3 / 20 * (n - 1) ≤ θ)
  (e2 : 0 < θ) (hs : 3 * b < 2 * n) (h0 : b * (n + 15 / 4 + θ) ≤ 2 * (C + I))
include hn e1 e2 e3 e4 hs h0

lemma sm0 (hb : 4 ≤ b) (h1 : 2 * I ≤ b * (b - 1)) : 2 * n ≤ C := by
  nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]

lemma sm0' (hb : 3 ≤ b) (h1 : 2 * I ≤ b * (b - 1)) : n ≤ C := by
  nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]

lemma sm1 (h1 : 2 * I ≤ b * (b - 1) + b * 2) : (2 ≤ b → 2 ≤ C) ∧ (3 ≤ b → n + 2 ≤ C) :=
  ⟨fun hb => by nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)],
    fun hb => by nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]⟩

lemma sm1b (hb : 3 ≤ b) (h1 : 2 * I ≤ 2 * t + b * (b - 1)) :
    (2 * t ≤ b * 3 → n ≤ C + 1 / 6 * t) ∧ (2 * t ≤ b * 4 → n ≤ C + 1 / 3 * t) ∧
    (2 * t ≤ b * 5 → n ≤ C + 4 / 9 * t) ∧ (2 * t ≤ b * (b - 1) → n ≤ C + 1 / 2 * t) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]

lemma sm2 (hb : 2 ≤ b) (h1 : 2 * I ≤ b * (b - 1) + b * 4) : 4 ≤ C := by
  nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]

lemma sm2b (hb : 2 ≤ b) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    (2 * I ≤ b * (b - 1) + b * 6 → 2 ≤ C) ∧
    (2 * I ≤ 4 * t + b * (b - 1) + b * 2 → 2 - θ ≤ C + 4 / 9 * t) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]
end small

lemma wt_ge (N : ℕ) : (N : ℚ) - 2 ≤ wt N := by
  have : N ≤ wt N + 2 := by unfold wt; omega
  have : (N : ℚ) ≤ wt N + 2 := by exact_mod_cast this
  linarith

lemma wt_odd {N : ℕ} (h : N % 2 = 1) : (wt N : ℚ) = N - 1 := by
  have : wt N + 1 = N := by unfold wt; omega
  have : (wt N : ℚ) + 1 = N := by exact_mod_cast this
  linarith

lemma sh_ge (k : ℕ) : 1 / 6 ≤ sh k := by unfold sh; split_ifs <;> norm_num
lemma sh_cases {k : ℕ} (hk : 2 ≤ k) (h2 : k ≠ 2) : (k = 3 ∧ sh k = 1 / 6) ∨ (k = 4 ∧ sh k = 1 / 3) ∨
    (k = 5 ∧ sh k = 4 / 9) ∨ (6 ≤ k ∧ sh k = 1 / 2) := by
  rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with rfl | rfl | rfl | h
  · simp [sh]
  · simp [sh]
  · simp [sh]
  · right; right; right
    exact ⟨h, by rw [sh, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]⟩
end Num

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ}
  {Z : Finset V} {e o : ℕ}

section
variable (H : Sys τ s w n Z) {N : Normal τ e o} (hZ : ∀ z ∈ Z, N.π z = N.π s) {B : Finset N.P}
include H

/-- the share of an ordinary part -/
noncomputable def xo (N : Normal τ e o) (w n : ℚ) (B : Finset N.P) (Y : N.P) : ℚ :=
  if sz N Y = 2 then eta n - 2 else sh (sz N Y) * tt N w B Y

omit H in
lemma val_eq : val N w n Z s B = n * (wt B.card - (sg N s B).card) + CC N w Z s B +
    ∑ Y ∈ od N s B, xo N w n B Y + ta N w Z s B := by
  rw [val, ← sg_od, sum_union sg_od_disj, CC]
  have h1 : ∑ Y ∈ sg N s B, xx N w n Z B Y = ∑ Y ∈ sg N s B, cc N w Z B Y - (sg N s B).card * n := by
    rw [sum_congr rfl fun Y hY => show xx N w n Z B Y = cc N w Z B Y - n by
      rw [xx, ite_eq_left (mem_filter.1 hY).2.1], sum_sub_distrib, sum_const, nsmul_eq_mul]
  have h2 : ∑ Y ∈ od N s B, xx N w n Z B Y = ∑ Y ∈ od N s B, xo N w n B Y :=
    sum_congr rfl fun Y hY => by
      have := (mem_filter.1 hY).2.1
      rw [xx, xo, ite_eq_right (by omega)]
  rw [h1, h2]; ring

lemma xo_ge (Y : N.P) : -2 ≤ xo N w n B Y := by
  have := eta_pos H
  unfold xo; split_ifs
  · linarith
  · have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 6).trans (sh_ge (sz N Y))) (tt_nonneg H N B Y)
    linarith

lemma val_ge : n * (wt B.card - (sg N s B).card) + CC N w Z s B - 2 * (od N s B).card + ta N w Z s B ≤
    val N w n Z s B := by
  rw [val_eq]
  have := card_nsmul_le_sum (od N s B) (xo N w n B) (-2) fun Y _ => xo_ge H Y
  rw [nsmul_eq_mul] at this
  linarith

/-- the blocked triples at the singles of a block -/
noncomputable def be' (N : Normal τ e o) (w : ℚ) (Z : Finset V) (s : V) (B : Finset N.P) : ℚ :=
  ∑ Y ∈ sg N s B, bP N w Z Y

lemma be_nonneg : 0 ≤ be' N w Z s B := sum_nonneg fun Y _ => bP_nonneg H N Y

variable (hB : N.π s ∉ B)
include hB

omit H in
lemma card_B : B.card = (sg N s B).card + (od N s B).card := by
  rw [← card_union_of_disjoint sg_od_disj, sg_od, erase_eq_of_notMem hB]

include hZ in
/-- **Blocks without the special part**, unless too many points are singles of the block. -/
lemma row (hB' : B ∈ big N) (hc : 3 * ((sg N s B).card : ℚ) < 2 * n ∨ 2 * n ≤ 3 * ((RR N Z s B).card : ℚ) + 3) :
    0 ≤ val N w n Z s B + eta n * ∑ Y ∈ sg N s B, bP N w Z Y := by
  have hn := H.hn
  have e1 := eta_mul H
  have e2 := eta_pos H
  have e3 := eta_le H
  have e4 : 3 / 2 - 3 / 20 * (n - 1) ≤ eta n := by have := eta_tan hn (1 / 5); linarith
  have hNB := card_B hB
  have h3B : 3 ≤ B.card := (mem_filter.1 hB').2
  have hta := ta_nonneg H N (s := s) (Z := Z) B
  have hC := CC_nonneg H (N := N) (s := s) (B := B)
  have w1 := wt_ge B.card
  have hNq : (B.card : ℚ) = (sg N s B).card + (od N s B).card := by exact_mod_cast hNB
  have hbe : 0 ≤ ∑ Y ∈ sg N s B, bP N w Z Y := be_nonneg H
  have v1 := val_ge H (B := B) (s := s)
  have v2 := val_eq (N := N) (B := B) (s := s) (w := w) (n := n) (Z := Z)
  -- the bound by the number of singles
  have f0 : (sg N s B).card * (n + 15 / 4 + eta n) ≤
      2 * (CC N w Z s B + eta n * (∑ Y ∈ sg N s B, bP N w Z Y) + I3 N w s B) := by
    have a1 := CC_I3 H hZ (B := B)
    rw [AA, ← sum_bP_UP N H] at a1
    have a2 := CC_half H hZ (B := B)
    have a3 : (n + 15 / 4 + eta n) = n + eta n * n := by linarith
    rw [a3]
    have a4 : 2 * ∑ Y ∈ sg N s B, bP N w Z Y ≤ (sg N s B).card * n := by linarith
    nlinarith
  have f1 := F1 H hB
  have f2 := F2 H hB
  have hC' : 0 ≤ CC N w Z s B + eta n * ∑ Y ∈ sg N s B, bP N w Z Y := by
    have := mul_nonneg e2.le hbe; linarith
  have key : ∀ m : ℚ, 0 ≤ (CC N w Z s B + eta n * ∑ Y ∈ sg N s B, bP N w Z Y) + (n * m + ∑ Y ∈ od N s B, xo N w n B Y) →
      m ≤ wt B.card - (sg N s B).card → 0 ≤ val N w n Z s B + eta n * ∑ Y ∈ sg N s B, bP N w Z Y := by
    intro m h1 h2
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ n)
    linarith
  -- the cut bounds, if there are many singles
  have cut : ∀ S ⊆ od N s B, ∀ h : ℕ, h ≤ 4 → ∑ Y ∈ S, sz N Y = h → 2 * n ≤ 3 * ((sg N s B).card : ℚ) →
      Low n Z.card h (CC N w Z s B + eta n * ∑ Y ∈ sg N s B, bP N w Z Y + ∑ Y ∈ S, (sz N Y * n - tt N w B Y) +
        ∑ Y ∈ od N s B \ S, tt N w B Y) := by
    intro S hS h h4 hh hb
    have := hc.resolve_left (by linarith)
    refine Fw H hZ hB hS hB' hb (Nat.cast_nonneg _) (by exact_mod_cast h4) ?_
    rw [hh]; linarith
  have cut0 := cut ∅ (empty_subset _) 0 (by norm_num) (by simp)
  simp only [sum_empty, sdiff_empty, add_zero, Nat.cast_zero] at cut0
  generalize hCd : CC N w Z s B + eta n * ∑ Y ∈ sg N s B, bP N w Z Y = C at *
  rcases (by omega : (od N s B).card = 0 ∨ (od N s B).card = 1 ∨ (od N s B).card = 2 ∨ 3 ≤ (od N s B).card)
    with h | h | h | h
  · -- only singles
    have h' := card_eq_zero.1 h
    rw [h] at hNq hNB
    rw [h'] at f1 cut0 key
    simp only [sum_empty, mul_zero, zero_add, add_zero] at f1 cut0 key
    rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
    · have hb4 : (4 : ℚ) ≤ (sg N s B).card := by exact_mod_cast (by omega : 4 ≤ (sg N s B).card)
      have : 2 * n ≤ C := by
        rcases lt_or_ge (3 * ((sg N s B).card : ℚ)) (2 * n) with hs | hs
        · exact sm0 hn e1 e3 e4 e2 hs f0 hb4 f1
        · have := (cut0 hs).t5 hn; linarith
      refine key (-2) (by linarith) (by push_cast at hNq; linarith)
    · have hb3 : (3 : ℚ) ≤ (sg N s B).card := by exact_mod_cast (by omega : 3 ≤ (sg N s B).card)
      have : n ≤ C := by
        rcases lt_or_ge (3 * ((sg N s B).card : ℚ)) (2 * n) with hs | hs
        · exact sm0' hn e1 e3 e4 e2 hs f0 hb3 f1
        · have := (cut0 hs).t5 hn; linarith
      exact key (-1) (by linarith) (by rw [wt_odd hp, hNq]; push_cast; linarith)
  · -- one ordinary part
    obtain ⟨Y, hY⟩ := card_eq_one.1 h
    have hYB : Y ∈ od N s B := by rw [hY]; exact mem_singleton_self Y
    have hk := (mem_filter.1 hYB).2.1
    rw [h] at hNq hNB
    push_cast at hNq
    have cut1 := cut {Y} hY.symm.subset (sz N Y)
    rw [hY] at f1 f2 cut0 cut1 key
    simp only [sum_singleton, sdiff_self, bot_eq_empty, sum_empty, add_zero, forall_const] at f1 f2 cut0 cut1 key
    have hb2 : (2 : ℚ) ≤ (sg N s B).card := by exact_mod_cast (by omega : 2 ≤ (sg N s B).card)
    have ht := tt_nonneg H N B Y
    rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
    swap
    · -- an odd number of parts
      refine key 0 ?_ (by rw [wt_odd hp, hNq]; linarith)
      by_cases h2 : sz N Y = 2
      · rw [show xo N w n B Y = eta n - 2 by simp [xo, h2]]
        rw [h2] at f2 cut1
        push_cast at f2 cut1
        have : 2 ≤ C := by
          rcases lt_or_ge (3 * ((sg N s B).card : ℚ)) (2 * n) with hs | hs
          · exact (sm1 hn e1 e3 e4 e2 hs f0 f2).1 hb2
          · have := (cut0 hs).t2 hn (cut1 (by norm_num) hs); linarith
        linarith
      · rw [show xo N w n B Y = sh (sz N Y) * tt N w B Y by simp [xo, h2]]
        have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 6).trans (sh_ge (sz N Y))) ht
        linarith
    have hb3 : (3 : ℚ) ≤ (sg N s B).card := by exact_mod_cast (by omega : 3 ≤ (sg N s B).card)
    refine key (-1) ?_ (by linarith)
    by_cases h2 : sz N Y = 2
    · rw [show xo N w n B Y = eta n - 2 by simp [xo, h2]]
      rw [h2] at f2 cut1
      push_cast at f2 cut1
      have : n + 2 ≤ C := by
        rcases lt_or_ge (3 * ((sg N s B).card : ℚ)) (2 * n) with hs | hs
        · exact (sm1 hn e1 e3 e4 e2 hs f0 f2).2 hb3
        · have := (cut0 hs).t2 hn (cut1 (by norm_num) hs); linarith
      linarith
    · rw [show xo N w n B Y = sh (sz N Y) * tt N w B Y by simp [xo, h2]]
      obtain ⟨f3, f3'⟩ := F3 H hB hY
      rcases lt_or_ge (3 * ((sg N s B).card : ℚ)) (2 * n) with hs | hs
      · obtain ⟨r1, r2, r3, r4⟩ := sm1b hn e1 e3 e4 e2 hs f0 hb3 f1
        rcases sh_cases hk h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4]
        · have := r1 (by rw [h3] at f3'; exact_mod_cast f3'); linarith
        · have := r2 (by rw [h3] at f3'; exact_mod_cast f3'); linarith
        · have := r3 (by rw [h3] at f3'; exact_mod_cast f3'); linarith
        · have := r4 f3; linarith
      · have c0 := cut0 hs
        have c5 := c0.t5 hn
        rcases sh_cases hk h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4]
        · have := cut1 (by omega) hs
          rw [h3] at this; push_cast at this
          have := c0.t3 hn this; linarith
        · have := cut1 (by omega) hs
          rw [h3] at this; push_cast at this
          have := c0.t4 hn this; linarith
        · linarith
        · linarith
  · -- two ordinary parts
    rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
    swap
    · rw [wt_odd hp, hNq, h] at v1; push_cast at v1
      have := mul_nonneg e2.le hbe
      nlinarith
    rw [h] at hNq hNB
    push_cast at hNq
    have hb2 : (2 : ℚ) ≤ (sg N s B).card := by exact_mod_cast (by omega : 2 ≤ (sg N s B).card)
    refine key 0 ?_ (by linarith)
    rw [mul_zero, zero_add]
    -- one pair
    have one : ∀ Y Y', Y ≠ Y' → od N s B = {Y, Y'} → sz N Y = 2 → sz N Y' ≠ 2 →
        0 ≤ C + ∑ Y ∈ od N s B, xo N w n B Y := by
      intro Y Y' hne hY h1 h2
      have hk := (mem_filter.1 (by rw [hY]; simp : Y' ∈ od N s B)).2.1
      have hsd : ({Y, Y'} : Finset N.P) \ {Y} = {Y'} := by
        ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
        exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, h ▸ hne.symm⟩⟩
      have t1 := cut {Y} (by rw [hY]; simp) 2 (by norm_num) (by rw [sum_singleton, h1])
      obtain ⟨-, f4'⟩ := F4 H hB hne hY
      rw [hY, hsd] at t1
      rw [hY] at cut0 f2 ⊢
      simp only [sum_singleton, sum_pair hne, h1] at t1 cut0 f4' f2 ⊢
      push_cast at t1 f4' f2
      have ht := tt_nonneg H N B Y'
      rw [show xo N w n B Y = eta n - 2 by simp [xo, h1],
        show xo N w n B Y' = sh (sz N Y') * tt N w B Y' by simp [xo, h2]]
      rcases lt_or_ge (3 * ((sg N s B).card : ℚ)) (2 * n) with hs | hs
      · obtain ⟨r1, r2⟩ := sm2b hn e1 e3 e4 e2 hs f0 hb2 hC' ht
        have r3 := r2 f4'
        rcases sh_cases hk h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4]
        · rw [h3] at f2; push_cast at f2
          have := r1 (by linarith); linarith
        · rw [h3] at f2; push_cast at f2
          have := r1 (by linarith); linarith
        · linarith
        · linarith
      · have := (cut0 hs).t2 hn (t1 hs)
        have hs' := mul_le_mul_of_nonneg_right (sh_ge (sz N Y')) ht
        linarith
    obtain ⟨Y, Y', hne, hY⟩ := card_eq_two.1 h
    by_cases h1 : sz N Y = 2 <;> by_cases h2 : sz N Y' = 2
    · have t1 := cut (od N s B) subset_rfl 4 le_rfl (by rw [hY, sum_pair hne, h1, h2])
      rw [hY] at t1 f2 cut0 ⊢
      simp only [sum_pair hne, sdiff_self, bot_eq_empty, sum_empty, add_zero, h1, h2] at t1 f2 cut0 ⊢
      push_cast at t1 f2
      rw [show xo N w n B Y = eta n - 2 by simp [xo, h1], show xo N w n B Y' = eta n - 2 by simp [xo, h2]]
      rcases lt_or_ge (3 * ((sg N s B).card : ℚ)) (2 * n) with hs | hs
      · have := sm2 hn e1 e3 e4 e2 hs f0 hb2 (by linarith); linarith
      · have := (cut0 hs).t4' hn H.int (t1 hs); linarith
    · exact one Y Y' hne hY h1 h2
    · exact one Y' Y hne.symm (by rw [hY, pair_comm]) h2 h1
    · rw [hY, sum_pair hne, show xo N w n B Y = sh (sz N Y) * tt N w B Y by simp [xo, h1],
        show xo N w n B Y' = sh (sz N Y') * tt N w B Y' by simp [xo, h2]]
      have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 6).trans (sh_ge (sz N Y))) (tt_nonneg H N B Y)
      have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 6).trans (sh_ge (sz N Y'))) (tt_nonneg H N B Y')
      linarith
  · have h' : (3 : ℚ) ≤ (od N s B).card := by exact_mod_cast h
    have := mul_nonneg e2.le hbe
    nlinarith

include hZ in
/-- a block that contains nearly all points as singles -/
lemma row_all : (RR N Z s B = ∅ ∧ 0 ≤ val N w n Z s B) ∨
    (((RR N Z s B).card - (∑ Y ∈ od N s B, sz N Y : ℕ)) * (n + 1 - (RR N Z s B).card) - 4 * n ≤
      2 * val N w n Z s B ∧ (0 < (od N s B).card → ((RR N Z s B).card - (∑ Y ∈ od N s B, sz N Y : ℕ)) *
        (n + 1 - (RR N Z s B).card) - 4 * n < 2 * val N w n Z s B) ∧
        ((od N s B).card = 0 → RR N Z s B ≠ ∅)) := by
  have hn := H.hn
  have hNB := card_B hB
  have v1 := val_ge H (B := B) (s := s)
  have hta := ta_nonneg H N (s := s) (Z := Z) B
  have hC := CC_nonneg H (N := N) (s := s) (B := B)
  have w1 := wt_ge B.card
  have c0 := Fc H hZ hB (S := od N s B) subset_rfl
  rw [sdiff_self, bot_eq_empty, sum_empty, add_zero] at c0
  have hNq : (B.card : ℚ) = (sg N s B).card + (od N s B).card := by exact_mod_cast hNB
  rcases Nat.eq_zero_or_pos (od N s B).card with h | h
  · rw [h] at v1 hNq
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero] at v1 hNq
    by_cases h1 : RR N Z s B = ∅
    · left
      have f := Fz H hZ hB h1
      exact ⟨h1, by nlinarith⟩
    · right
      exact ⟨by nlinarith, fun h' => absurd h (by omega), fun _ => h1⟩
  · right
    have h' : (1 : ℚ) ≤ (od N s B).card := by exact_mod_cast h
    have : ((RR N Z s B).card - (∑ Y ∈ od N s B, sz N Y : ℕ)) * (n + 1 - (RR N Z s B).card) - 4 * n <
      2 * val N w n Z s B := by nlinarith
    exact ⟨this.le, fun _ => this, fun h0 => absurd h0 (by omega)⟩

end

end FaceAny
