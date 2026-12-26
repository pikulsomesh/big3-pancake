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
variable {n b c C I t t' k : ℚ}

lemma conc {p α : ℚ} (h1 : p ≤ b) (h2 : p + b + α ≤ n) : p * (n - α - p) ≤ b * (n - α - b) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℚ) ≤ n - α - p - b)]

lemma num0 (hn : 20 ≤ n) (hb : 3 ≤ b) (h0 : b * n ≤ 2 * (C + I)) (h1 : 2 * I ≤ b * (b - 1))
    (hc : 3 * b < 2 * n ∨ 5 ≤ c) (h2 : c * (n + 1 - c) ≤ 2 * C)
    (h3 : 2 * n ≤ 3 * b → 2 * n ≤ 3 * c → n ^ 2 ≤ 9 * C) : n ≤ C ∧ (6 ≤ b → 2 * n ≤ C) := by
  rcases lt_or_ge (3 * b) (2 * n) with h | h
  · constructor
    · have := conc (n := n) (α := -1) hb (by linarith); linarith
    · intro h6; have := conc (n := n) (α := -1) h6 (by linarith); linarith
  · have hc : 5 ≤ c := hc.resolve_left (by linarith)
    suffices 2 * n ≤ C from ⟨by linarith, fun _ => this⟩
    rcases lt_or_ge (3 * c) (2 * n) with h' | h'
    · have := conc (n := n) (α := -1) hc (by linarith); linarith
    · have := h3 h h'; nlinarith

lemma num1 (hn : 20 ≤ n) (hb : 2 ≤ b) (h0 : b * n ≤ 2 * (C + I)) (h1 : 2 * I ≤ b * (b - 1) + b * 2)
    (hc : 3 * b < 2 * n ∨ 5 ≤ c) (h2 : (c - 2) * (n + 1 - c) ≤ 2 * C)
    (h3 : 2 * n ≤ 3 * b → 2 * n ≤ 3 * c → n ^ 2 ≤ 9 * (C + t))
    (h4 : 2 * n ≤ 3 * b → 2 * n ≤ 3 * (c - 2) → n ^ 2 ≤ 9 * (C + (2 * n - t))) :
    2 ≤ C ∧ (3 ≤ b → n + 2 ≤ C) := by
  rcases lt_or_ge (3 * b) (2 * n) with h | h
  · constructor
    · have := conc (n := n) (α := 1) hb (by linarith); linarith
    · intro h6; have := conc (n := n) (α := 1) h6 (by linarith); linarith
  · have hc : 5 ≤ c := hc.resolve_left (by linarith)
    suffices n + 2 ≤ C from ⟨by linarith, fun _ => this⟩
    rcases lt_or_ge (3 * (c - 2)) (2 * n) with h' | h'
    · have := conc (n := n) (b := c - 2) (p := 3) (α := 1) (by linarith) (by linarith); linarith
    · have := h3 h (by linarith); have := h4 h h'; nlinarith

lemma num1b (hn : 20 ≤ n) (hb : b = 3 ∨ 5 ≤ b) (hC : 0 ≤ C) (ht : 0 ≤ t) (h0 : b * n ≤ 2 * (C + I))
    (h1 : 2 * I ≤ 2 * t + b * (b - 1)) (t1 : 2 * t ≤ b * (b - 1)) (t2 : 2 * t ≤ b * k)
    (hc : 3 * b < 2 * n ∨ 5 ≤ c) (h2 : (c - k) * (n + 1 - c) ≤ 2 * C) (h2' : c * (n + 1 - c) ≤ 2 * (C + t))
    (h3 : 2 * n ≤ 3 * b → 2 * n ≤ 3 * c → n ^ 2 ≤ 9 * (C + t))
    (h4 : 2 * n ≤ 3 * b → 2 * n ≤ 3 * (c - k) → n ^ 2 ≤ 9 * (C + (k * n - t))) :
    n ≤ C + 1 / 2 * t ∧ (k = 3 → n ≤ C + 1 / 4 * t) ∧ (k = 4 → n ≤ C + 2 / 5 * t) := by
  have hb3 : 3 ≤ b := by rcases hb with h | h <;> linarith
  rcases lt_or_ge (3 * b) (2 * n) with h | h
  · refine ⟨?_, ?_, ?_⟩
    · rcases hb with rfl | hb
      · linarith
      · have := conc (n := n) (α := -1) hb (by linarith); linarith
    · rintro rfl
      have := conc (n := n) (α := 5 / 4) hb3 (by linarith); linarith
    · rintro rfl
      have := conc (n := n) (α := 7 / 5) hb3 (by linarith); linarith
  · have hc : 5 ≤ c := hc.resolve_left (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · rcases lt_or_ge (3 * c) (2 * n) with h' | h'
      · have := conc (n := n) (α := -1) hc (by linarith); linarith
      · have := h3 h h'; nlinarith
    · rintro rfl
      rcases lt_or_ge (3 * (c - 3)) (2 * n) with h' | h'
      · have := conc (n := n) (b := c - 9 / 4) (p := 11 / 4) (α := 5 / 4) (by linarith) (by linarith)
        linarith
      · have := h3 h (by linarith); have := h4 h h'; nlinarith
    · rintro rfl
      rcases lt_or_ge (3 * (c - 4)) (2 * n) with h' | h'
      · have := conc (n := n) (b := c - 12 / 5) (p := 13 / 5) (α := 7 / 5) (by linarith) (by linarith)
        linarith
      · have := h3 h (by linarith); have := h4 h h'; nlinarith

lemma num2 (hn : 20 ≤ n) (hb : 2 ≤ b) (h0 : b * n ≤ 2 * (C + I)) (h1 : 2 * I ≤ b * (b - 1) + b * 4)
    (hc : 3 * b < 2 * n ∨ 5 ≤ c) (h2 : (c - 4) * (n + 1 - c) ≤ 2 * C)
    (h3 : 2 * n ≤ 3 * b → 2 * n ≤ 3 * c → n ^ 2 ≤ 9 * (C + (t + t')))
    (h4 : 2 * n ≤ 3 * b → 2 * n ≤ 3 * (c - 4) → n ^ 2 ≤ 9 * (C + ((2 * n - t) + (2 * n - t')))) :
    4 ≤ C := by
  rcases lt_or_ge (3 * b) (2 * n) with h | h
  · have := conc (n := n) (α := 3) hb (by linarith); linarith
  · have hc : 5 ≤ c := hc.resolve_left (by linarith)
    rcases lt_or_ge (3 * (c - 4)) (2 * n) with h' | h'
    · have := conc (n := n) (b := c - 4) (p := 1) (α := 3) (by linarith) (by linarith); linarith
    · have := h3 h (by linarith); have := h4 h h'; nlinarith

lemma num2b (hn : 20 ≤ n) (hb : b = 2 ∨ 4 ≤ b) (hC : 0 ≤ C) (ht : 0 ≤ t') (h0 : b * n ≤ 2 * (C + I))
    (h1 : I ≤ b * (b - 1) + b * 2) (h1' : 2 * I ≤ 4 * t' + b * (b - 1) + b * 2)
    (hc : 3 * b < 2 * n ∨ 5 ≤ c) (h2 : (c - 2) * (n + 1 - c) ≤ 2 * (C + t'))
    (h3 : 2 * n ≤ 3 * b → 2 * n ≤ 3 * c → n ^ 2 ≤ 9 * (C + (t + t')))
    (h4 : 2 * n ≤ 3 * b → 2 * n ≤ 3 * (c - 2) → n ^ 2 ≤ 9 * (C + (2 * n - t) + t')) :
    2 ≤ C + 1 / 4 * t' := by
  rcases lt_or_ge (3 * b) (2 * n) with h | h
  · rcases hb with rfl | hb
    · linarith
    · have := conc (n := n) (α := 1) hb (by linarith); linarith
  · have hc : 5 ≤ c := hc.resolve_left (by linarith)
    rcases lt_or_ge (3 * (c - 2)) (2 * n) with h' | h'
    · have := conc (n := n) (b := c - 2) (p := 3) (α := 1) (by linarith) (by linarith); linarith
    · have := h3 h (by linarith); have := h4 h h'; nlinarith

lemma wt_ge (N : ℕ) : (N : ℚ) - 2 ≤ wt N := by
  have : N ≤ wt N + 2 := by unfold wt; omega
  have : (N : ℚ) ≤ wt N + 2 := by exact_mod_cast this
  linarith

lemma wt_odd {N : ℕ} (h : N % 2 = 1) : (wt N : ℚ) = N - 1 := by
  have : wt N + 1 = N := by unfold wt; omega
  have : (wt N : ℚ) + 1 = N := by exact_mod_cast this
  linarith

lemma sh_ge (k : ℕ) : 1 / 4 ≤ sh k := by unfold sh; split_ifs <;> norm_num
end Num

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ}
  {Z : Finset V} {e o : ℕ}

section
variable (H : Sys τ s w n Z) {N : Normal τ e o} (hZ : ∀ z ∈ Z, N.π z = N.π s) {B : Finset N.P}
include H

/-- the share of an ordinary part -/
noncomputable def xo (N : Normal τ e o) (w : ℚ) (B : Finset N.P) (Y : N.P) : ℚ :=
  if sz N Y = 2 then -2 else sh (sz N Y) * tt N w B Y

omit H in
lemma val_eq : val N w n Z s B = n * (wt B.card - (sg N s B).card) + CC N w Z s B +
    ∑ Y ∈ od N s B, xo N w B Y + ta N w Z s B := by
  rw [val, ← sg_od, sum_union sg_od_disj, CC]
  have h1 : ∑ Y ∈ sg N s B, xx N w n Z B Y = ∑ Y ∈ sg N s B, cc N w Z B Y - (sg N s B).card * n := by
    rw [sum_congr rfl fun Y hY => show xx N w n Z B Y = cc N w Z B Y - n by
      rw [xx, ite_eq_left (mem_filter.1 hY).2.1], sum_sub_distrib, sum_const, nsmul_eq_mul]
  have h2 : ∑ Y ∈ od N s B, xx N w n Z B Y = ∑ Y ∈ od N s B, xo N w B Y :=
    sum_congr rfl fun Y hY => by
      have := (mem_filter.1 hY).2.1
      rw [xx, xo, ite_eq_right (by omega)]
  rw [h1, h2]; ring

lemma xo_ge (Y : N.P) : -2 ≤ xo N w B Y := by
  unfold xo; split_ifs
  · exact le_rfl
  · have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 4).trans (sh_ge (sz N Y))) (tt_nonneg H N B Y)
    linarith

lemma val_ge : n * (wt B.card - (sg N s B).card) + CC N w Z s B - 2 * (od N s B).card + ta N w Z s B ≤
    val N w n Z s B := by
  rw [val_eq]
  have := card_nsmul_le_sum (od N s B) (xo N w B) (-2) fun Y _ => xo_ge H Y
  rw [nsmul_eq_mul] at this
  linarith

variable (hB : N.π s ∉ B)
include hB

omit H in
lemma card_B : B.card = (sg N s B).card + (od N s B).card := by
  rw [← card_union_of_disjoint sg_od_disj, sg_od, erase_eq_of_notMem hB]

include hZ in
/-- **Blocks without the special part**, unless nearly all points are singles of the block. -/
lemma row (hB' : B ∈ big N) (hc : 3 * ((sg N s B).card : ℚ) < 2 * n ∨ 5 ≤ (RR N Z s B).card)
    (h4 : ¬ ((sg N s B).card = 4 ∧ od N s B = ∅)) : 0 ≤ val N w n Z s B := by
  have hn := H.hn
  have hNB := card_B hB
  have h3B : 3 ≤ B.card := (mem_filter.1 hB').2
  have v1 := val_ge H (B := B) (s := s)
  have hta := ta_nonneg H N (s := s) (Z := Z) B
  have hC := CC_nonneg H (N := N) (s := s) (B := B)
  have w1 := wt_ge B.card
  have hc' : 3 * ((sg N s B).card : ℚ) < 2 * n ∨ (5 : ℚ) ≤ (RR N Z s B).card := by
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (by exact_mod_cast h)
  have f0 := CC_half H hZ (B := B)
  have f1 := F1 H hB
  have f2 := F2 H hB
  have c0 := Fc H hZ hB (S := ∅) (empty_subset _)
  have t0 := Ft H hZ hB (S := ∅) (empty_subset _) hB'
  simp only [sum_empty, sdiff_empty, Nat.cast_zero, sub_zero, add_zero] at c0 t0
  have hNq : (B.card : ℚ) = (sg N s B).card + (od N s B).card := by exact_mod_cast hNB
  rcases (by omega : (od N s B).card = 0 ∨ (od N s B).card = 1 ∨ (od N s B).card = 2 ∨ 3 ≤ (od N s B).card)
    with h | h | h | h
  · -- only singles
    have h' := card_eq_zero.1 h
    rw [h] at hNq hNB v1
    rw [h'] at f1 c0 t0
    simp only [sum_empty, mul_zero, zero_add, add_zero] at f1 c0 t0
    have hb3 : (3 : ℚ) ≤ (sg N s B).card := by exact_mod_cast (by omega : 3 ≤ (sg N s B).card)
    obtain ⟨r1, r2⟩ := num0 hn hb3 f0 f1 hc' c0 t0
    push_cast at *
    rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
    · have h6 : 6 ≤ (sg N s B).card := by
        have : (sg N s B).card ≠ 4 := fun h => h4 ⟨h, h'⟩
        omega
      have := r2 (by exact_mod_cast h6)
      nlinarith
    · rw [wt_odd hp] at v1; nlinarith
  · -- one ordinary part
    obtain ⟨Y, hY⟩ := card_eq_one.1 h
    have hYB : Y ∈ od N s B := by rw [hY]; exact mem_singleton_self Y
    have hk := (mem_filter.1 hYB).2.1
    rw [h] at hNq hNB
    have c1 := Fc H hZ hB (S := {Y}) hY.symm.subset
    have t1 := Ft H hZ hB (S := {Y}) hY.symm.subset hB'
    have v := val_eq (N := N) (B := B) (s := s) (w := w) (n := n) (Z := Z)
    rw [hY] at f1 f2 c0 c1 t0 t1 v
    simp only [sum_singleton, sdiff_self, bot_eq_empty, sum_empty, add_zero] at f1 f2 c0 c1 t0 t1 v
    push_cast at hNq
    have hb2 : (2 : ℚ) ≤ (sg N s B).card := by exact_mod_cast (by omega : 2 ≤ (sg N s B).card)
    have ht := tt_nonneg H N B Y
    rcases eq_or_ne (sz N Y) 2 with h2 | h2
    · have hx : xo N w B Y = -2 := by simp [xo, h2]
      rw [h2] at f2 c1 t1
      push_cast at f2 c1 t1
      obtain ⟨r1, r2⟩ := num1 hn hb2 f0 f2 hc' c1 t0 t1
      rw [hx] at v
      rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
      · have := r2 (by exact_mod_cast (by omega : 3 ≤ (sg N s B).card))
        nlinarith
      · rw [wt_odd hp] at v; rw [v, hNq]; ring_nf at *; linarith
    · have hx : xo N w B Y = sh (sz N Y) * tt N w B Y := by simp [xo, h2]
      have hs := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 4).trans (sh_ge (sz N Y))) ht
      rw [hx] at v
      rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
      · obtain ⟨f3, f3'⟩ := F3 H hB hY
        have hb : ((sg N s B).card : ℚ) = 3 ∨ (5 : ℚ) ≤ (sg N s B).card := by
          rcases (by omega : (sg N s B).card = 3 ∨ 5 ≤ (sg N s B).card) with h | h
          · left; exact_mod_cast h
          · right; exact_mod_cast h
        obtain ⟨r1, r2, r3⟩ := num1b hn hb hC ht f0 f1 f3 f3' hc' c1 c0 t0 t1
        have key : n ≤ CC N w Z s B + sh (sz N Y) * tt N w B Y := by
          unfold sh; split_ifs with a a'
          · exact r2 (by exact_mod_cast a)
          · exact r3 (by exact_mod_cast a')
          · exact r1
        nlinarith
      · rw [wt_odd hp] at v; rw [v, hNq]; ring_nf at *; linarith
  · -- two ordinary parts
    rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
    swap
    · rw [wt_odd hp, hNq, h] at v1; push_cast at v1; nlinarith
    rw [h] at hNq hNB
    push_cast at hNq
    have hb2 : 2 ≤ (sg N s B).card := by omega
    have hb2' : (2 : ℚ) ≤ (sg N s B).card := by exact_mod_cast hb2
    have v0 : CC N w Z s B + ∑ Y ∈ od N s B, xo N w B Y ≤ val N w n Z s B := by
      rw [val_eq]; nlinarith
    refine le_trans ?_ v0
    -- one pair
    have one : ∀ Y Y', Y ≠ Y' → od N s B = {Y, Y'} → sz N Y = 2 → sz N Y' ≠ 2 →
        0 ≤ CC N w Z s B + ∑ Y ∈ od N s B, xo N w B Y := by
      intro Y Y' hne hY h1 h2
      have hsd : ({Y, Y'} : Finset N.P) \ {Y} = {Y'} := by
        ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
        exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, h ▸ hne.symm⟩⟩
      have c1 := Fc H hZ hB (S := {Y}) (by rw [hY]; simp)
      have t1 := Ft H hZ hB (S := {Y}) (by rw [hY]; simp) hB'
      obtain ⟨f4, f4'⟩ := F4 H hB hne hY
      rw [hY, hsd] at c1 t1
      rw [hY] at t0 ⊢
      simp only [sum_singleton, sum_pair hne, h1] at c1 t1 t0 f4 f4' ⊢
      push_cast at c1 t1 f4 f4'
      have ht := tt_nonneg H N B Y'
      have hb : ((sg N s B).card : ℚ) = 2 ∨ (4 : ℚ) ≤ (sg N s B).card := by
        rcases (by omega : (sg N s B).card = 2 ∨ 4 ≤ (sg N s B).card) with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      have r := num2b hn hb hC ht f0 f4 f4' hc' c1 t0 t1
      have hs := mul_le_mul_of_nonneg_right (sh_ge (sz N Y')) ht
      rw [show xo N w B Y = -2 by simp [xo, h1], show xo N w B Y' = sh (sz N Y') * tt N w B Y' by simp [xo, h2]]
      linarith
    obtain ⟨Y, Y', hne, hY⟩ := card_eq_two.1 h
    by_cases h1 : sz N Y = 2 <;> by_cases h2 : sz N Y' = 2
    · have c1 := Fc H hZ hB (S := od N s B) subset_rfl
      have t1 := Ft H hZ hB (S := od N s B) subset_rfl hB'
      rw [hY] at c1 t1 f2 t0 ⊢
      simp only [sum_pair hne, sdiff_self, bot_eq_empty, sum_empty, add_zero, h1, h2] at c1 t1 f2 t0 ⊢
      norm_num at c1 t1 f2
      have r := num2 hn hb2' f0 f2 hc' c1 t0 t1
      rw [show xo N w B Y = -2 by simp [xo, h1], show xo N w B Y' = -2 by simp [xo, h2]]
      linarith
    · exact one Y Y' hne hY h1 h2
    · exact one Y' Y hne.symm (by rw [hY, pair_comm]) h2 h1
    · rw [hY, sum_pair hne, show xo N w B Y = sh (sz N Y) * tt N w B Y by simp [xo, h1],
        show xo N w B Y' = sh (sz N Y') * tt N w B Y' by simp [xo, h2]]
      have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 4).trans (sh_ge (sz N Y))) (tt_nonneg H N B Y)
      have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 4).trans (sh_ge (sz N Y'))) (tt_nonneg H N B Y')
      linarith
  · have h' : (3 : ℚ) ≤ (od N s B).card := by exact_mod_cast h
    nlinarith

include hZ in
/-- blocks of four singles -/
lemma row4 (h : (sg N s B).card = 4) (h' : od N s B = ∅) :
    2 * n - 6 - ∑ x ∈ AA N s B, bl τ w Z x ≤ val N w n Z s B := by
  have f1 := F1 H hB
  have f0 := CC_I3 H hZ (B := B)
  have hNB := card_B hB
  have v := val_ge H (B := B) (s := s)
  have hta := ta_nonneg H N (s := s) (Z := Z) B
  rw [h, h'] at hNB
  simp only [card_empty, add_zero] at hNB
  rw [h, h', show wt B.card = 2 by rw [hNB]; rfl] at v
  rw [h, h'] at f1
  rw [h] at f0
  simp only [sum_empty, card_empty] at f1 v
  push_cast at *
  linarith

include hZ in
/-- blocks that contain nearly all points as singles -/
lemma row_all (hB' : B ∈ big N) (h1 : 1 ≤ (RR N Z s B).card) (h2 : (RR N Z s B).card ≤ 4) :
    2 * ((RR N Z s B).card : ℚ) - 2 * n < val N w n Z s B := by
  have hn := H.hn
  have hNB := card_B hB
  have h3B : 3 ≤ B.card := (mem_filter.1 hB').2
  have v1 := val_ge H (B := B) (s := s)
  have hta := ta_nonneg H N (s := s) (Z := Z) B
  have hC := CC_nonneg H (N := N) (s := s) (B := B)
  have w1 := wt_ge B.card
  have c0 := Fc H hZ hB (S := ∅) (empty_subset _)
  simp only [sum_empty, sdiff_empty, Nat.cast_zero, sub_zero] at c0
  have hNq : (B.card : ℚ) = (sg N s B).card + (od N s B).card := by exact_mod_cast hNB
  have h1' : (1 : ℚ) ≤ (RR N Z s B).card := by exact_mod_cast h1
  have h2' : ((RR N Z s B).card : ℚ) ≤ 4 := by exact_mod_cast h2
  rcases Nat.eq_zero_or_pos (od N s B).card with h | h
  · rw [card_eq_zero.1 h] at c0
    rw [h] at v1 hNq
    simp only [sum_empty, add_zero, Nat.cast_zero, mul_zero, sub_zero] at c0 v1 hNq
    nlinarith
  · have h' : (1 : ℚ) ≤ (od N s B).card := by exact_mod_cast h
    nlinarith

include hZ in
lemma row_zero (h1 : RR N Z s B = ∅) : 0 ≤ val N w n Z s B := by
  have hn := H.hn
  have hNB := card_B hB
  have v1 := val_ge H (B := B) (s := s)
  have hta := ta_nonneg H N (s := s) (Z := Z) B
  have w1 := wt_ge B.card
  have f := Fz H hZ hB h1
  have h : od N s B = ∅ := by
    refine eq_empty_of_forall_notMem fun Y hY => ?_
    obtain ⟨x, hx⟩ := N.surj Y
    have h2 := (RR_card H hZ (S := od N s B) subset_rfl).1 ((mem_UP N).2 (hx ▸ hY : N.π x ∈ od N s B))
    rw [h1] at h2; exact absurd h2 (notMem_empty _)
  rw [h] at v1 hNB
  have hNq : (B.card : ℚ) = (sg N s B).card := by exact_mod_cast hNB
  simp only [card_empty, Nat.cast_zero, mul_zero, sub_zero] at v1
  nlinarith

end

end FaceAny
