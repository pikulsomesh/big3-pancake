import FaceOverlap.Parts
import FaceAny.Rows

/-! The value of a block, by its shape. A block is never negative, unless its singles are all but at most
four of the points outside `P`. -/

namespace FaceOverlap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open FaceAny (np μ K μ_add μ_mul μ_sum μ_le μ_nonneg μ_congr μ_card μ_pos np_pos np_add np_mono np_sum
  np_biUnion inc pairs PY mem_PY ct_eq card_PY PY_disj ct_le_sz UP mem_UP UP_eq card_UP np_UP)
open FaceAny (wt_ge wt_odd)
open Classical

section Num
variable {n b C I t c : ℚ}

section small
variable (hn : 20 ≤ n) (hs : 3 * b < 2 * n) (h0 : b * (n + 4) ≤ 2 * (C + I))
include hn hs h0

lemma sm0 (h1 : 2 * I ≤ b * (b - 1)) : (4 ≤ b → 2 * n ≤ C) ∧ (3 ≤ b → n ≤ C) :=
  ⟨fun hb => by nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)],
    fun hb => by nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]⟩

lemma sm1 (h1 : 2 * I ≤ b * (b - 1) + b * 2) : (2 ≤ b → 2 ≤ C) ∧ (3 ≤ b → n + 2 ≤ C) :=
  ⟨fun hb => by nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)],
    fun hb => by nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]⟩

lemma sm1b (hb : 3 ≤ b) (h1 : 2 * I ≤ 2 * t + b * (b - 1)) :
    (2 * t ≤ b * 3 → n ≤ C + 1 / 4 * t) ∧ (2 * t ≤ b * 4 → n ≤ C + 2 / 5 * t) ∧
    (2 * t ≤ b * (b - 1) → n ≤ C + 1 / 2 * t) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]

lemma sm2 (hb : 2 ≤ b) (h1 : 2 * I ≤ b * (b - 1) + b * 4) : 4 ≤ C := by
  nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]

lemma sm2b (hb : 2 ≤ b) (hC : 0 ≤ C) (_ht : 0 ≤ t) (h : 2 * I ≤ 4 * t + b * (b - 1) + b * 2) :
    2 ≤ C + 1 / 4 * t := by
  nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hs.le)]
end small

/-- the degree bound from `c` points outside, if `c` is not large -/
lemma deg_c (hn : 20 ≤ n) (h5 : 5 ≤ c) (hc : 3 * c ≤ 2 * n + 12) :
    5 * n ≤ c * (n + 5 - c) ∧ 3 * n ≤ (c - 2) * (n + 5 - c) ∧ 2 * n ≤ (c - 3) * (n + 5 - c) ∧
      n ≤ (c - 4) * (n + 5 - c) := by
  have := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 hc)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
end Num

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w n m l : ℚ} {P : Finset V}

section
variable (H : Sys τ w n m P) {N : Normal τ} {B : Finset N.P}
include H

/-- **A block without three-part triples at `P`.** -/
lemma row (hB : B ∈ big N) (hl : 1 / 2 ≤ l) (hP : ∀ t, In3 N B t → np τ P t = 0)
    (hc : 3 * ((sg N P B).card : ℚ) < 2 * n ∨ 5 ≤ (RR N P B).card) : 0 ≤ val N w n l P B := by
  have hn := H.hn
  have hNB := card_B (N := N) (P := P) (B := B)
  have h3B : 3 ≤ B.card := (mem_filter.1 hB).2
  have hC := CC_nonneg H (N := N) (B := B)
  have w1 := wt_ge B.card
  have hNq : (B.card : ℚ) = (sg N P B).card + (od N P B).card := by exact_mod_cast hNB
  have v1 := val_ge H (N := N) (B := B) (by linarith : 0 ≤ l)
  have v2 := val_eq H (N := N) (B := B) (l := l)
  have f0 := CC_half H (N := N) (B := B)
  have f1 := F1 H (N := N) (B := B)
  -- the parts, with a share of at least `1/4` or `1/2`
  have hut : ∀ Y, uu N w P B Y = tt N w B Y := fun Y => μ_congr fun t => by
    by_cases h : In3 N B t
    · have h1 := hP t h
      have h2 : ct N Y t ≤ np τ (PY N Y \ P) t + np τ P t := by
        rw [ct_eq, ← np_add sdiff_disjoint, sdiff_union_self_eq_union]
        exact np_mono subset_union_left t
      have h3 := np_le_ct (P := P) N Y t
      simp only [h, ite_true]; omega
    · simp [h]
  have ho : ∀ Y ∈ od N P B, (Y ∉ Sp N P ∧ sz N Y = 2 ∧ xx N w n l P B Y = -2) ∨
      (Y ∉ Sp N P ∧ sz N Y = 3 ∧ xx N w n l P B Y = 1 / 4 * tt N w B Y) ∨
      (Y ∉ Sp N P ∧ sz N Y = 4 ∧ xx N w n l P B Y = 2 / 5 * tt N w B Y) ∨
      1 / 2 * tt N w B Y ≤ xx N w n l P B Y := by
    intro Y hY
    have ht := tt_nonneg H N B Y
    rcases xx_od H (l := l) hY with ⟨-, h⟩ | ⟨h0, ⟨h1, h⟩ | ⟨h1, h⟩⟩
    · rw [hut] at h
      exact Or.inr (Or.inr (Or.inr (by rw [h]; nlinarith)))
    · exact Or.inl ⟨h0, h1, h⟩
    · rcases shr_cases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4] at h
      · exact Or.inr (Or.inl ⟨h0, h3, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h0, h3, h⟩))
      · exact Or.inr (Or.inr (Or.inr h.ge))
  have ho' : ∀ Y ∈ od N P B, xx N w n l P B Y = -2 ∧ Y ∉ Sp N P ∧ sz N Y = 2 ∨
      1 / 4 * tt N w B Y ≤ xx N w n l P B Y := by
    intro Y hY
    have ht := tt_nonneg H N B Y
    rcases ho Y hY with ⟨h0, h1, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | h
    · exact Or.inl ⟨h, h0, h1⟩
    all_goals right; linarith
  have key : ∀ k : ℚ, 0 ≤ CC N w P B + (n * k + ∑ Y ∈ od N P B, xx N w n l P B Y) →
      k ≤ wt B.card - (sg N P B).card → 0 ≤ val N w n l P B := by
    intro k h1 h2
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ n)
    linarith
  -- many singles: the degree bound or the cut bound
  have big : ∀ S ⊆ od N P B, (∀ Y ∈ S, Y ∉ Sp N P) → ∑ Y ∈ S, sz N Y ≤ 4 →
      2 * n ≤ 3 * ((sg N P B).card : ℚ) →
      (5 * n ≤ ((RR N P B).card : ℚ) * (n + 5 - (RR N P B).card) ∧
        3 * n ≤ ((RR N P B).card - 2 : ℚ) * (n + 5 - (RR N P B).card) ∧
        2 * n ≤ ((RR N P B).card - 3 : ℚ) * (n + 5 - (RR N P B).card) ∧
        n ≤ ((RR N P B).card - 4 : ℚ) * (n + 5 - (RR N P B).card) ∧
        ((RR N P B).card - (∑ Y ∈ S, sz N Y : ℕ)) * (n + 5 - (RR N P B).card) ≤
          2 * (CC N w P B + ∑ Y ∈ od N P B \ S, tt N w B Y)) ∨
      11 / 5 * n ≤ CC N w P B + ∑ Y ∈ S, (n * sz N Y - tt N w B Y) + ∑ Y ∈ od N P B \ S, tt N w B Y := by
    intro S hS hS' h4 hb
    have h5 : (5 : ℚ) ≤ (RR N P B).card := by exact_mod_cast hc.resolve_left (by linarith)
    rcases le_total (3 * ((RR N P B).card : ℚ)) (2 * n + 12) with h | h
    · obtain ⟨a1, a2, a3, a4⟩ := deg_c hn h5 h
      exact Or.inl ⟨a1, a2, a3, a4, Fc H hS hS'⟩
    · refine Or.inr (Fw H hS hS' hb ?_)
      have : ((∑ Y ∈ S, sz N Y : ℕ) : ℚ) ≤ 4 := by exact_mod_cast h4
      linarith
  have big0 : 2 * n ≤ 3 * ((sg N P B).card : ℚ) → 11 / 5 * n ≤ CC N w P B + ∑ Y ∈ od N P B, tt N w B Y := by
    intro hb
    rcases big ∅ (empty_subset _) (by simp) (by simp) hb with ⟨h1, -, -, -, h2⟩ | h
    · simp only [sum_empty, Nat.cast_zero, sub_zero, sdiff_empty] at h2
      linarith
    · simpa using h
  rcases (by omega : (od N P B).card = 0 ∨ (od N P B).card = 1 ∨ (od N P B).card = 2 ∨ 3 ≤ (od N P B).card)
    with h | h | h | h
  · -- only singles
    have h' := card_eq_zero.1 h
    rw [h] at hNq hNB
    rw [h'] at f1 big0 key
    simp only [sum_empty, mul_zero, zero_add, add_zero] at f1 big0 key
    rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
    · have hb4 : (4 : ℚ) ≤ (sg N P B).card := by exact_mod_cast (by omega : 4 ≤ (sg N P B).card)
      have : 2 * n ≤ CC N w P B := by
        rcases lt_or_ge (3 * ((sg N P B).card : ℚ)) (2 * n) with hs | hs
        · exact (sm0 hn hs f0 f1).1 hb4
        · linarith [big0 hs]
      exact key (-2) (by linarith) (by push_cast at hNq; linarith)
    · have hb3 : (3 : ℚ) ≤ (sg N P B).card := by exact_mod_cast (by omega : 3 ≤ (sg N P B).card)
      have : n ≤ CC N w P B := by
        rcases lt_or_ge (3 * ((sg N P B).card : ℚ)) (2 * n) with hs | hs
        · exact (sm0 hn hs f0 f1).2 hb3
        · linarith [big0 hs]
      exact key (-1) (by linarith) (by rw [wt_odd hp, hNq]; push_cast; linarith)
  · -- one other part
    obtain ⟨Y, hY⟩ := card_eq_one.1 h
    have hYB : Y ∈ od N P B := by rw [hY]; exact mem_singleton_self Y
    rw [h] at hNq hNB
    push_cast at hNq
    have f2 := F2 H (N := N) (B := B)
    have big1 := big {Y} hY.symm.subset
    rw [hY] at f1 f2 big0 big1 key
    simp only [sum_singleton, sdiff_self, bot_eq_empty, sum_empty, add_zero, mem_singleton, forall_eq] at f1 f2 big0 big1 key
    have hb2 : (2 : ℚ) ≤ (sg N P B).card := by exact_mod_cast (by omega : 2 ≤ (sg N P B).card)
    have ht := tt_nonneg H N B Y
    have pair : Y ∉ Sp N P → sz N Y = 2 → 2 ≤ CC N w P B ∧ (3 ≤ ((sg N P B).card : ℚ) → n + 2 ≤ CC N w P B) := by
      intro h0 h1
      rw [h1] at f2 big1
      push_cast at f2 big1
      rcases lt_or_ge (3 * ((sg N P B).card : ℚ)) (2 * n) with hs | hs
      · have := sm1 hn hs f0 (f2 h0)
        exact ⟨this.1 hb2, this.2⟩
      · have a0 := big0 hs
        rcases big1 h0 (by norm_num) hs with ⟨-, a2, -, -, a3⟩ | a
        · exact ⟨by linarith, fun _ => by linarith⟩
        · exact ⟨by linarith, fun _ => by linarith⟩
    rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
    swap
    · -- an odd number of parts
      refine key 0 ?_ (by rw [wt_odd hp, hNq]; linarith)
      rcases ho' Y hYB with ⟨h1, h2, h3⟩ | h1
      · rw [h1]; linarith [(pair h2 h3).1]
      · linarith
    have hb3 : (3 : ℚ) ≤ (sg N P B).card := by exact_mod_cast (by omega : 3 ≤ (sg N P B).card)
    refine key (-1) ?_ (by linarith)
    obtain ⟨f3, f3'⟩ := F3 H hY
    rcases ho Y hYB with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | h2
    · rw [h2]; linarith [(pair h0 h1).2 hb3]
    · rw [h2]
      have f3' := f3' h0
      rw [h1] at f3' big1
      push_cast at f3' big1
      rcases lt_or_ge (3 * ((sg N P B).card : ℚ)) (2 * n) with hs | hs
      · linarith [(sm1b hn hs f0 hb3 f1).1 f3']
      · have a0 := big0 hs
        rcases big1 h0 (by norm_num) hs with ⟨-, -, a2, -, a3⟩ | a <;> linarith
    · rw [h2]
      have f3' := f3' h0
      rw [h1] at f3' big1
      push_cast at f3' big1
      rcases lt_or_ge (3 * ((sg N P B).card : ℚ)) (2 * n) with hs | hs
      · linarith [(sm1b hn hs f0 hb3 f1).2.1 f3']
      · have a0 := big0 hs
        rcases big1 h0 (by norm_num) hs with ⟨a1, -, -, a2, a3⟩ | a
        · have a4 := Fc H (N := N) (B := B) (empty_subset _) (by simp)
          rw [hY] at a4
          simp only [sum_empty, Nat.cast_zero, sub_zero, sdiff_empty, sum_singleton] at a4
          linarith
        · linarith
    · rcases lt_or_ge (3 * ((sg N P B).card : ℚ)) (2 * n) with hs | hs
      · linarith [(sm1b hn hs f0 hb3 f1).2.2 f3]
      · linarith [big0 hs]
  · -- two other parts
    rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
    swap
    · rw [wt_odd hp, hNq, h] at v1; push_cast at v1
      nlinarith
    rw [h] at hNq hNB
    push_cast at hNq
    have hb2 : (2 : ℚ) ≤ (sg N P B).card := by exact_mod_cast (by omega : 2 ≤ (sg N P B).card)
    refine key 0 ?_ (by linarith)
    rw [mul_zero, zero_add]
    have one : ∀ Y Y', Y ≠ Y' → od N P B = {Y, Y'} → xx N w n l P B Y = -2 ∧ Y ∉ Sp N P ∧ sz N Y = 2 →
        1 / 4 * tt N w B Y' ≤ xx N w n l P B Y' → 0 ≤ CC N w P B + ∑ Y ∈ od N P B, xx N w n l P B Y := by
      rintro Y Y' hne hY ⟨h1, h2, h3⟩ h4
      have hsd : ({Y, Y'} : Finset N.P) \ {Y} = {Y'} := by
        ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
        exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, h ▸ hne.symm⟩⟩
      have t1 := big {Y} (by rw [hY]; simp) (by simpa using h2) (by rw [sum_singleton, h3]; norm_num)
      have f4 := F4 H hne hY h2
      rw [hY, hsd] at t1
      rw [hY] at big0 ⊢
      simp only [sum_singleton, sum_pair hne, h3] at t1 big0 f4 ⊢
      push_cast at t1 f4
      have ht := tt_nonneg H N B Y'
      rw [h1]
      rcases lt_or_ge (3 * ((sg N P B).card : ℚ)) (2 * n) with hs | hs
      · linarith [sm2b hn hs f0 hb2 hC ht f4]
      · have a0 := big0 hs
        rcases t1 hs with ⟨-, a2, -, -, a3⟩ | a <;> linarith
    obtain ⟨Y, Y', hne, hY⟩ := card_eq_two.1 h
    have m1 : Y ∈ od N P B := by rw [hY]; simp
    have m2 : Y' ∈ od N P B := by rw [hY]; simp
    rcases ho' Y m1 with h1 | h1 <;> rcases ho' Y' m2 with h2 | h2
    · have hall : ∀ X ∈ od N P B, X ∉ Sp N P := by
        rw [hY]; intro X hX; rw [mem_insert, mem_singleton] at hX
        rcases hX with rfl | rfl
        exacts [h1.2.1, h2.2.1]
      have t1 := big (od N P B) subset_rfl hall (by rw [hY, sum_pair hne, h1.2.2, h2.2.2])
      have f2 := F2 H hall
      rw [hY] at t1 f2 big0 ⊢
      simp only [sum_pair hne, sdiff_self, bot_eq_empty, sum_empty, add_zero, h1.2.2, h2.2.2] at t1 f2 big0 ⊢
      push_cast at t1 f2
      rw [h1.1, h2.1]
      rcases lt_or_ge (3 * ((sg N P B).card : ℚ)) (2 * n) with hs | hs
      · linarith [sm2 hn hs f0 hb2 (by linarith)]
      · have a0 := big0 hs
        rcases t1 hs with ⟨-, -, -, a2, a3⟩ | a <;> linarith
    · exact one Y Y' hne hY h1 h2
    · exact one Y' Y hne.symm (by rw [hY, pair_comm]) h2 h1
    · rw [hY, sum_pair hne]
      linarith [tt_nonneg H N B Y, tt_nonneg H N B Y']
  · have h' : (3 : ℚ) ≤ (od N P B).card := by exact_mod_cast h
    nlinarith

/-- every block lacks less than `2n`, if the singles leave some points outside -/
lemma val_all (hl : 0 ≤ l) (h : 1 ≤ (RR N P B).card) (h' : (RR N P B).card ≤ 4) : -(2 * n) < val N w n l P B := by
  have hn := H.hn
  have v1 := val_ge H (N := N) (B := B) hl
  have w1 := wt_ge B.card
  have hNq : (B.card : ℚ) = (sg N P B).card + (od N P B).card := by exact_mod_cast card_B
  have f := Fc H (N := N) (B := B) (empty_subset _) (by simp)
  simp only [sum_empty, Nat.cast_zero, sub_zero, sdiff_empty] at f
  have h1 : (1 : ℚ) ≤ (RR N P B).card := by exact_mod_cast h
  have h2 : ((RR N P B).card : ℚ) ≤ 4 := by exact_mod_cast h'
  have hC := CC_nonneg H (N := N) (B := B)
  rcases Nat.eq_zero_or_pos (od N P B).card with h0 | h0
  · rw [card_eq_zero.1 h0, sum_empty, add_zero] at f
    rw [h0] at v1 hNq
    push_cast at v1 hNq
    nlinarith
  · have h0' : (1 : ℚ) ≤ (od N P B).card := by exact_mod_cast h0
    nlinarith

end

end FaceOverlap
