import ReflCore.Sys

/-! What a part with three or more bags can lose. -/

namespace ReflCore

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode
open ReflMap hiding hh
open ReflFine hiding Sy al
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L) (N : Normal (ta tr bag))
include H

lemma deg_split (p : P) : lq N p + lr N p + un tr bag p = m := by
  rw [lq, lr, card_filter_add_card_filter_not, card_Lu, H.deg]

lemma nine : (0 : ℚ) < m ∧ (9 / m : ℚ) ≤ 1 / 2 ∧ (9 / m : ℚ) * m = 9 ∧ (0 : ℚ) ≤ 9 / m := by
  have hm : (85 : ℚ) ≤ m := by exact_mod_cast (by have := H.hm; omega : 85 ≤ m)
  refine ⟨by linarith, ?_, by field_simp, by positivity⟩
  rw [div_le_iff₀ (by linarith)]; linarith

/-- The loss as a sum over the bags. -/
lemma hh_le (Y : N.P) : hh m N Y ≤ 2 * m +
    ∑ v ∈ univ.filter (fun v => N.π v = Y), (∑ p ∈ fb bag v, ff m N p - m) := by
  obtain ⟨h1, h2⟩ := lr_sum N H.card3 Y
  rw [sum_sub_distrib, ← sum_pts N Y, sum_const, nsmul_eq_mul, hh]
  change _ ≤ 2 * (m : ℚ) + (_ - (sz N Y : ℚ) * m)
  simp only [ff]
  rw [sum_add_distrib, ← mul_sum, ← sum_div, h1, h2]
  have h6 : (0 : ℚ) ≤ 9 / m * (3 * cE N Y + cL N Y) := by positivity
  have h7 : (0 : ℚ) ≤ cL N Y := by positivity
  linarith

lemma ff_sat (p : P) : ff m N p ≤ (m - un tr bag p) / 2 := by
  have h1 : (lq N p + lr N p + un tr bag p : ℚ) = m := by exact_mod_cast deg_split H N p
  have h2 := mul_le_mul_of_nonneg_right (nine H).2.1 (Nat.cast_nonneg (α := ℚ) (lr N p))
  rw [ff]; linarith

lemma ff_low (p : P) : ff m N p ≤ lq N p / 2 + 9 := by
  have h1 : (lq N p + lr N p + un tr bag p : ℚ) = m := by exact_mod_cast deg_split H N p
  obtain ⟨-, -, h3, h4⟩ := nine H
  have h5 : (0 : ℚ) ≤ lq N p := by positivity
  have h6 : (0 : ℚ) ≤ un tr bag p := by positivity
  have h2 := mul_le_mul_of_nonneg_left (show (lr N p : ℚ) ≤ m by linarith) h4
  rw [ff]; linarith

omit H in
lemma lq_le (p : P) : lq N p ≤ uln tr bag (pts N (pa N p)) p := by
  refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) fun t _ t' _ h => Subtype.ext h
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  have h1 := (mem_filter.1 h1).2
  rw [ct_eq] at h2
  have h2' : 1 < ((tr t.1).filter fun q => pa N q = pa N p).card := by omega
  obtain ⟨q, hq, hne⟩ := exists_mem_ne h2' p
  obtain ⟨h3, h4⟩ := mem_filter.1 hq
  exact mem_filter.2 ⟨mem_At.2 h1, t.2, q, h3, hne, (mem_pts N).2 h4⟩

/-- The usable lines at `p` in the part, by the other bags. -/
lemma lq_k {p : P} {v : V} (hp : p ∈ fb bag v) :
    lq N p + 2 * (fb bag v).card ≤ 2 * (pts N (N.π v)).card := by
  have e := mem_fb.1 hp
  have h1 := lq_le N p
  rw [pa, e] at h1
  have h2 : uln tr bag (pts N (N.π v)) p ≤ uln tr bag (pts N (N.π v) \ fb bag v) p :=
    uln_mono fun q h1 h2 => mem_sdiff.2 ⟨h1, fun h => h2 (by rw [e, mem_fb.1 h])⟩
  have h3 := (uln_le (bag := bag) (pts N (N.π v) \ fb bag v) p).trans (H.lnk_le' _ p)
  have h4 : fb bag v ⊆ pts N (N.π v) := fun q hq => (mem_pts N).2 (by rw [pa, mem_fb.1 hq])
  have h5 := card_sdiff_add_card_eq_card h4
  omega

lemma k_bound (v : V) : ∑ p ∈ fb bag v, ff m N p ≤
    (fb bag v).card * ((pts N (N.π v)).card - (fb bag v).card + 9) := by
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp => ?_
  have h1 := ff_low H N p
  have h2 : (lq N p + 2 * (fb bag v).card : ℚ) ≤ 2 * (pts N (N.π v)).card := by
    exact_mod_cast lq_k H N hp
  linarith

lemma un_two {p : P} (h0 : p ∈ M₀ ∪ M₁) (h1 : p ∉ M₀ ∩ M₁) : ff m N p ≤ (m - 2) / 2 := by
  have h2 := ff_sat H N p
  have h3 : (2 : ℚ) ≤ un tr bag p := by
    rw [un_eq p H.card3]; exact_mod_cast (H.mt p h0 h1).trans (Nat.le_add_right _ _)
  linarith

/-- A pair, by the lines of its two points. -/
lemma pair_bound {M M' : Finset P} (hnr : ∀ p ∈ M, lnk tr M p ≤ 2 * L)
    (hM : M ⊆ M₀ ∪ M₁) (hJ : ∀ p ∈ M, p ∉ M' → p ∉ M₀ ∩ M₁) {v : V} (h : TW tr bag L M M' v) :
    ∑ p ∈ fb bag v, ff m N p ≤ m - 2 ∧
    ∑ p ∈ fb bag v, ff m N p ≤ (pts N (N.π v) \ M).card + 3 * L + 18 ∧
    ∑ p ∈ fb bag v, ff m N p ≤ 2 * ((pts N (N.π v)).card - 2 + 9) := by
  obtain ⟨x, x', hne, a1, a2, b1, b2, e, hl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [e, sum_pair hne]
    have := un_two H N (hM a1) (hJ x a1 a2)
    have := un_two H N (hM b1) (hJ x' b1 b2)
    linarith
  · have hx : bag x = v := mem_fb.1 (by rw [e]; simp)
    have hx' : bag x' = v := mem_fb.1 (by rw [e]; simp)
    rw [e, sum_pair hne]
    have h1 := ff_low H N x
    have h2 := ff_low H N x'
    have key : ∀ y ∈ M, bag y = v → lq N y ≤ 2 * L + lnk tr (pts N (N.π v) \ M) y := by
      intro y hy e
      have h3 := lq_le N y
      rw [pa, e] at h3
      have h4 : uln tr bag (pts N (N.π v)) y ≤ uln tr bag (M ∪ (pts N (N.π v) \ M)) y :=
        uln_mono fun q h1 _ => by
          by_cases h : q ∈ M
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_sdiff.2 ⟨h1, h⟩)
      have h5 := (uln_le (bag := bag) (tr := tr) (M ∪ (pts N (N.π v) \ M)) y).trans (lnk_union _ _ _)
      have h6 := hnr y hy
      omega
    have h3 := key x a1 hx
    have h4 := key x' b1 hx'
    have h5 := hl (pts N (N.π v) \ M)
    have h6 : (lq N x + lq N x' : ℚ) ≤ 2 * (pts N (N.π v) \ M).card + 6 * L := by
      exact_mod_cast (by omega : lq N x + lq N x' ≤ 2 * (pts N (N.π v) \ M).card + 6 * L)
    linarith
  · have h1 := k_bound H N v
    have h2 : (fb bag v).card = 2 := by rw [e, card_pair hne]
    rw [h2] at h1; push_cast at h1; exact h1

/-- A bag with a point in both bands. -/
lemma J_bound {v : V} (h : TJ bag M₀ M₁ v) :
    ∑ p ∈ fb bag v, ff m N p ≤ m + 2 * L + 3 + (pts N (N.π v) \ (M₀ ∪ M₁)).card ∧
    ∑ p ∈ fb bag v, ff m N p ≤ 3 * ((pts N (N.π v)).card - 3 + 9) := by
  obtain ⟨y, x, x', y0, y1, a1, a2, b1, b2, e⟩ := h
  have n1 : y ≠ x := fun h => a2 (h ▸ y1)
  have n2 : y ≠ x' := fun h => b2 (h ▸ y0)
  have n3 : x ≠ x' := fun h => a2 (h ▸ b1)
  have n4 : y ∉ ({x, x'} : Finset P) := by simp [n1, n2]
  constructor
  · have hy : bag y = v := mem_fb.1 (by rw [e]; simp)
    rw [e, sum_insert n4, sum_pair n3]
    have h1 := un_two H N (mem_union_left _ a1) (fun h => a2 (mem_inter.1 h).2)
    have h2 := un_two H N (mem_union_right _ b1) (fun h => b2 (mem_inter.1 h).1)
    have h3 := ff_low H N y
    have h4 := lq_le N y
    rw [pa, hy] at h4
    have h5 : uln tr bag (pts N (N.π v)) y ≤
        uln tr bag ((M₀ ∪ M₁) ∪ (pts N (N.π v) \ (M₀ ∪ M₁))) y := uln_mono fun q h1 _ => by
      by_cases h : q ∈ M₀ ∪ M₁
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.2 ⟨h1, h⟩)
    have h6 := uln_union (tr := tr) (bag := bag) (M₀ ∪ M₁) (pts N (N.π v) \ (M₀ ∪ M₁)) y
    have h7 := H.uJ y (mem_inter.2 ⟨y0, y1⟩)
    have h8 := (uln_le (bag := bag) (pts N (N.π v) \ (M₀ ∪ M₁)) y).trans (H.lnk_le' _ y)
    have h9 : (lq N y + 8 : ℚ) ≤ 4 * L + 2 * (pts N (N.π v) \ (M₀ ∪ M₁)).card := by
      exact_mod_cast (by omega : lq N y + 8 ≤ 4 * L + 2 * (pts N (N.π v) \ (M₀ ∪ M₁)).card)
    linarith
  · have h1 := k_bound H N v
    have h2 : (fb bag v).card = 3 := by rw [e, card_insert_of_notMem n4, card_pair n3]
    rw [h2] at h1; push_cast at h1; exact h1

lemma S_bound {v : V} (h : TS bag M₀ M₁ v) : ∑ p ∈ fb bag v, ff m N p ≤ m / 2 ∧
    ∑ p ∈ fb bag v, ff m N p ≤ (pts N (N.π v)).card + 8 := by
  obtain ⟨x, -, -, e⟩ := h
  constructor
  · rw [e, sum_singleton]
    have h1 := ff_sat H N x
    have : (0 : ℚ) ≤ un tr bag x := by positivity
    linarith
  · have h1 := k_bound H N v
    rw [show (fb bag v).card = 1 by rw [e, card_singleton]] at h1
    push_cast at h1; linarith

/-- The special bag. -/
lemma C_bound {v : V} (h : fb bag v = C) :
    ∑ p ∈ fb bag v, ff m N p ≤ m - (M₀.card + M₁.card) / 4 + 4 * L + 18 +
      2 * ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card ∧
    ∑ p ∈ fb bag v, ff m N p ≤ 4 * ((pts N (N.π v)).card - 4 + 9) := by
  have hsub : fb bag v ⊆ pts N (N.π v) := fun q hq => (mem_pts N).2 (by rw [pa, mem_fb.1 hq])
  constructor
  · have hin : ∀ p ∈ C, bag p = v := fun p hp => mem_fb.1 (by rw [h]; exact hp)
    have h1 : P₁ ∈ C.erase P₀ := mem_erase.2 ⟨H.h01.symm, H.h1⟩
    rw [h, ← add_sum_erase _ _ H.h0, ← add_sum_erase _ _ h1]
    have h2 : ∑ p ∈ (C.erase P₀).erase P₁, ff m N p ≤ ((C.erase P₀).erase P₁).card *
        (2 * L + 9 + ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card : ℚ) := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      obtain ⟨n1, hp⟩ := mem_erase.1 hp
      obtain ⟨n0, hp⟩ := mem_erase.1 hp
      have h3 := ff_low H N p
      have h4 := lq_le N p
      rw [pa, hin p hp] at h4
      have h5 : uln tr bag (pts N (N.π v)) p ≤
          uln tr bag ((M₀ ∪ M₁) ∪ ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C)) p := uln_mono fun q h1 h2 => by
        by_cases h : q ∈ M₀ ∪ M₁
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨h1, h⟩, fun h => h2
            ((hin q h).trans (hin p hp).symm)⟩)
      have h6 := uln_union (tr := tr) (bag := bag) (M₀ ∪ M₁) ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C) p
      have h7 := (uln_le (bag := bag) (M₀ ∪ M₁) p).trans (H.low p hp n0 n1)
      have h8 := (uln_le (bag := bag) ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C) p).trans (H.lnk_le' _ p)
      have h9 : (lq N p : ℚ) ≤ 4 * L + 2 * ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card := by
        exact_mod_cast (by omega : lq N p ≤ 4 * L + 2 * ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card)
      linarith
    have h3 : (((C.erase P₀).erase P₁).card : ℚ) ≤ 2 := by
      have := H.C4
      rw [card_erase_of_mem h1, card_erase_of_mem H.h0]
      exact_mod_cast (by omega : C.card - 1 - 1 ≤ 2)
    have h4 := mul_le_mul_of_nonneg_right h3
      (show (0 : ℚ) ≤ 2 * L + 9 + ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card by positivity)
    have h5 := ff_sat H N P₀
    have h6 := ff_sat H N P₁
    have h7 : (M₀.card + M₁.card : ℚ) ≤ 2 * (un tr bag P₀ + un tr bag P₁) := by exact_mod_cast H.pole'
    linarith
  · refine (k_bound H N v).trans ?_
    have h1 : ((fb bag v).card : ℚ) ≤ 4 := by rw [h]; exact_mod_cast H.C4
    have h2 : ((fb bag v).card : ℚ) ≤ (pts N (N.π v)).card := by exact_mod_cast card_le_card hsub
    have h3 : (1 : ℚ) ≤ (fb bag v).card := by
      rw [h]; exact_mod_cast card_pos.2 ⟨_, H.h0⟩
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)]

/-! ### The sizes -/

lemma cn0 (Y : N.P) : cn N L M₀ M₁ P₀ Y 0 ≤ 1 := by
  rw [cn, card_le_one]
  have : ∀ v ∈ ki N L M₀ M₁ P₀ Y 0, v = bag P₀ := by
    intro v hv
    have := (mem_filter.1 hv).2
    unfold kd at this
    by_contra h
    rw [ite_eq_right h] at this
    split_ifs at this <;> exact absurd this (by decide)
  intro v hv w hw
  rw [this v hv, this w hw]

lemma sz_eq (Y : N.P) : sz N Y = ∑ i, cn N L M₀ M₁ P₀ Y i := by
  rw [sz, card_eq_sum_card_fiberwise (f := kd tr bag L M₀ M₁ P₀) (t := univ) fun _ _ => mem_univ _]
  rfl

/-- Sizes of sets of points, by the numbers of bags. -/
lemma size_le (Y : N.P) (X : Finset P) (c : Fin 5 → ℚ) (h0 : ((C ∩ X).card : ℚ) ≤ c 0)
    (h1 : ∀ v, TJ bag M₀ M₁ v → ((fb bag v ∩ X).card : ℚ) ≤ c 1)
    (h2 : ∀ v, TW tr bag L M₀ M₁ v → ((fb bag v ∩ X).card : ℚ) ≤ c 2)
    (h3 : ∀ v, TW tr bag L M₁ M₀ v → ((fb bag v ∩ X).card : ℚ) ≤ c 3)
    (h4 : ∀ v, TS bag M₀ M₁ v → ((fb bag v ∩ X).card : ℚ) ≤ c 4) :
    ((pts N Y ∩ X).card : ℚ) ≤ ∑ i, cn N L M₀ M₁ P₀ Y i * c i := by
  rw [card_pts]
  refine sum_ki_le N Y _ c fun v _ => ?_
  rcases H.kind v with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
  exacts [h ▸ h0, h1 v h, h2 v h, h3 v h, h4 v h]

omit H in
lemma TJ.card {v : V} (h : TJ bag M₀ M₁ v) : (fb bag v).card = 3 ∧ (fb bag v ∩ M₀).card = 2 ∧
    (fb bag v ∩ M₁).card = 2 := by
  obtain ⟨y, x, x', y0, y1, a1, a2, b1, b2, e⟩ := h
  have n1 : y ≠ x := fun h => a2 (h ▸ y1)
  have n2 : y ≠ x' := fun h => b2 (h ▸ y0)
  have n3 : x ≠ x' := fun h => a2 (h ▸ b1)
  refine ⟨by rw [e, card_insert_of_notMem (by simp [n1, n2]), card_pair n3], ?_, ?_⟩
  · rw [← card_pair n1, e]; congr 1; ext z
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd h b2]
    · rintro (rfl | rfl)
      exacts [⟨Or.inl rfl, y0⟩, ⟨Or.inr (Or.inl rfl), a1⟩]
  · rw [← card_pair n2, e]; congr 1; ext z
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      exacts [Or.inl rfl, absurd h a2, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨Or.inl rfl, y1⟩, ⟨Or.inr (Or.inr rfl), b1⟩]

omit H in
lemma TW.card {M M' : Finset P} {v : V} (h : TW tr bag L M M' v) : (fb bag v).card = 2 ∧
    (fb bag v ∩ M).card = 2 := by
  obtain ⟨x, x', hne, a1, a2, b1, b2, e, -⟩ := h
  refine ⟨by rw [e, card_pair hne], ?_⟩
  rw [inter_eq_left.2, e, card_pair hne]
  rw [e]; intro z hz
  rw [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

omit H in
lemma TS.card {v : V} (h : TS bag M₀ M₁ v) : (fb bag v).card = 1 := by
  obtain ⟨x, -, -, e⟩ := h
  rw [e, card_singleton]

/-- All sizes of a part. -/
lemma sizes (Y : N.P) :
    ((pts N Y).card : ℚ) ≤ 2 * cn N L M₀ M₁ P₀ Y 2 + 2 * cn N L M₀ M₁ P₀ Y 3 +
      3 * cn N L M₀ M₁ P₀ Y 1 + cn N L M₀ M₁ P₀ Y 4 + 4 * cn N L M₀ M₁ P₀ Y 0 ∧
    ((pts N Y \ M₀).card : ℚ) ≤ 2 * cn N L M₀ M₁ P₀ Y 3 + cn N L M₀ M₁ P₀ Y 1 + cn N L M₀ M₁ P₀ Y 4 +
      4 * cn N L M₀ M₁ P₀ Y 0 ∧
    ((pts N Y \ M₁).card : ℚ) ≤ 2 * cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 1 + cn N L M₀ M₁ P₀ Y 4 +
      4 * cn N L M₀ M₁ P₀ Y 0 ∧
    ((pts N Y \ (M₀ ∪ M₁)).card : ℚ) ≤ cn N L M₀ M₁ P₀ Y 4 + 4 * cn N L M₀ M₁ P₀ Y 0 ∧
    (((pts N Y \ (M₀ ∪ M₁)) \ C).card : ℚ) ≤ cn N L M₀ M₁ P₀ Y 4 ∧
    (2 * cn N L M₀ M₁ P₀ Y 2 + 2 * cn N L M₀ M₁ P₀ Y 3 + 4 * cn N L M₀ M₁ P₀ Y 1 : ℚ) ≤
      M₀.card + M₁.card := by
  have c4 : ∀ X : Finset P, ((C ∩ X).card : ℚ) ≤ 4 := fun X => by
    exact_mod_cast (card_le_card inter_subset_left).trans H.C4
  have le : ∀ v (X : Finset P), ((fb bag v ∩ X).card : ℚ) ≤ (fb bag v).card := fun v X => by
    exact_mod_cast card_le_card inter_subset_left
  have off : ∀ v (X : Finset P), ((fb bag v ∩ Xᶜ).card : ℚ) = (fb bag v).card - (fb bag v ∩ X).card := by
    intro v X
    rw [eq_sub_iff_add_eq, ← sdiff_eq_inter_compl]
    exact_mod_cast card_sdiff_add_card_inter _ _
  have big : ∀ v, TJ bag M₀ M₁ v ∨ TW tr bag L M₀ M₁ v ∨ TW tr bag L M₁ M₀ v →
      fb bag v ⊆ M₀ ∪ M₁ := by
    rintro v (⟨y, x, x', y0, y1, a1, a2, b1, b2, e⟩ | ⟨x, x', hne, a1, a2, b1, b2, e, -⟩ |
      ⟨x, x', hne, a1, a2, b1, b2, e, -⟩) z hz <;> rw [e] at hz <;>
      simp only [mem_insert, mem_singleton] at hz <;> rw [mem_union]
    · rcases hz with rfl | rfl | rfl <;> tauto
    · rcases hz with rfl | rfl <;> tauto
    · rcases hz with rfl | rfl <;> tauto
  have zero : ∀ v, TJ bag M₀ M₁ v ∨ TW tr bag L M₀ M₁ v ∨ TW tr bag L M₁ M₀ v →
      ((fb bag v ∩ (M₀ ∪ M₁)ᶜ).card : ℚ) ≤ 0 := by
    intro v h
    rw [off, inter_eq_left.2 (big v h)]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := size_le H N Y univ ![4, 3, 2, 2, 1] (c4 _) (fun v h => (le _ _).trans (by rw [h.card.1]; norm_num))
      (fun v h => (le _ _).trans (by rw [h.card.1]; norm_num))
      (fun v h => (le _ _).trans (by rw [h.card.1]; norm_num))
      (fun v h => (le _ _).trans (by rw [h.card]; norm_num))
    rw [inter_univ, Fin.sum_univ_five] at h
    simp only [Matrix.cons_val] at h
    linarith
  · have h := size_le H N Y M₀ᶜ ![4, 1, 0, 2, 1] (c4 _)
      (fun v h => by rw [off, h.card.1, h.card.2.1]; norm_num)
      (fun v h => by rw [off, h.card.1, h.card.2]; norm_num)
      (fun v h => (le _ _).trans (by rw [h.card.1]; norm_num))
      (fun v h => (le _ _).trans (by rw [h.card]; norm_num))
    rw [← sdiff_eq_inter_compl, Fin.sum_univ_five] at h
    simp only [Matrix.cons_val] at h
    linarith
  · have h := size_le H N Y M₁ᶜ ![4, 1, 2, 0, 1] (c4 _)
      (fun v h => by rw [off, h.card.1, h.card.2.2]; norm_num)
      (fun v h => (le _ _).trans (by rw [h.card.1]; norm_num))
      (fun v h => by rw [off, h.card.1, h.card.2]; norm_num)
      (fun v h => (le _ _).trans (by rw [h.card]; norm_num))
    rw [← sdiff_eq_inter_compl, Fin.sum_univ_five] at h
    simp only [Matrix.cons_val] at h
    linarith
  · have h := size_le H N Y (M₀ ∪ M₁)ᶜ ![4, 0, 0, 0, 1] (c4 _)
      (fun v h => zero v (Or.inl h)) (fun v h => zero v (Or.inr (Or.inl h)))
      (fun v h => zero v (Or.inr (Or.inr h)))
      (fun v h => (le _ _).trans (by rw [h.card]; norm_num))
    rw [← sdiff_eq_inter_compl, Fin.sum_univ_five] at h
    simp only [Matrix.cons_val] at h
    linarith
  · have sub : ∀ v, ((fb bag v ∩ ((M₀ ∪ M₁)ᶜ ∩ Cᶜ)).card : ℚ) ≤ (fb bag v ∩ (M₀ ∪ M₁)ᶜ).card := fun v => by
      exact_mod_cast card_le_card (inter_subset_inter_left inter_subset_left)
    have h := size_le H N Y ((M₀ ∪ M₁)ᶜ ∩ Cᶜ) ![0, 0, 0, 0, 1]
      (by
        have : C ∩ ((M₀ ∪ M₁)ᶜ ∩ Cᶜ) = ∅ := by
          ext z; simp only [mem_inter, mem_compl, notMem_empty, iff_false]; tauto
        rw [this]; simp)
      (fun v h => (sub v).trans (zero v (Or.inl h))) (fun v h => (sub v).trans (zero v (Or.inr (Or.inl h))))
      (fun v h => (sub v).trans (zero v (Or.inr (Or.inr h))))
      (fun v h => (le _ _).trans (by rw [h.card]; norm_num))
    rw [← inter_assoc, ← sdiff_eq_inter_compl, ← sdiff_eq_inter_compl, Fin.sum_univ_five] at h
    simp only [Matrix.cons_val] at h
    linarith
  · have h := sum_ki_ge (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀) N Y
      (fun v => ((fb bag v ∩ M₀).card + (fb bag v ∩ M₁).card : ℚ)) ![0, 4, 2, 2, 0] (by
        intro v _
        have n1 : (0 : ℚ) ≤ (fb bag v ∩ M₀).card := by positivity
        have n2 : (0 : ℚ) ≤ (fb bag v ∩ M₁).card := by positivity
        rcases H.kind v with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
          simp only [Matrix.cons_val]
        · linarith
        · rw [h.card.2.1, h.card.2.2]; norm_num
        · rw [h.card.2]; push_cast; linarith
        · rw [h.card.2]; push_cast; linarith
        · linarith)
    rw [Fin.sum_univ_five, sum_add_distrib, ← card_pts, ← card_pts] at h
    simp only [Matrix.cons_val] at h
    have h1 : ((pts N Y ∩ M₀).card : ℚ) ≤ M₀.card := by exact_mod_cast card_le_card inter_subset_right
    have h2 : ((pts N Y ∩ M₁).card : ℚ) ≤ M₁.card := by exact_mod_cast card_le_card inter_subset_right
    linarith

/-- the loss that is allowed for the bags of a part -/
noncomputable def al (L m : ℕ) (M₀ M₁ : Finset P) (P₀ : P) (N : Normal (ta tr bag)) (Y : N.P) : ℚ :=
  cn N L M₀ M₁ P₀ Y 0 * (7 * L + 20) + cn N L M₀ M₁ P₀ Y 1 * 5

/-- **The loss of a part.** -/
theorem loss {Y : N.P} (h3 : 3 ≤ sz N Y) (hJ : cn N L M₀ M₁ P₀ Y 1 + 2 ≤ L) :
    hh m N Y ≤ al L m M₀ M₁ P₀ N Y := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := sizes H N Y
  have hc := cn0 H N Y
  have hz := sz_eq H N Y
  rw [Fin.sum_univ_five] at hz
  rw [hz] at h3
  refine (hh_le H N Y).trans ?_
  rw [al]
  set n0 := cn N L M₀ M₁ P₀ Y 2
  set n1 := cn N L M₀ M₁ P₀ Y 3
  set nj := cn N L M₀ M₁ P₀ Y 1
  set ns := cn N L M₀ M₁ P₀ Y 4
  set lam := cn N L M₀ M₁ P₀ Y 0
  set k : ℚ := 2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam with hk
  have hM₀ : M₀ ⊆ M₀ ∪ M₁ := subset_union_left
  have hM₁ : M₁ ⊆ M₀ ∪ M₁ := subset_union_right
  have h1 := sum_ki_le (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀) N Y
    (fun v => ∑ p ∈ fb bag v, ff m N p - m)
    ![min (4 * L + 26 + 2 * ns - (n0 + n1) / 2 - nj) (4 * (k - 4) + 36 - m),
      min (2 * L + 3 + ns + 4 * lam) (3 * (k - 3) + 27 - m),
      min (-2) (min (2 * n1 + nj + ns + 4 * lam + 3 * L + 18 - m) (2 * (k - 2) + 18 - m)),
      min (-2) (min (2 * n0 + nj + ns + 4 * lam + 3 * L + 18 - m) (2 * (k - 2) + 18 - m)),
      min (-m / 2) (k + 8 - m)] (by
    rintro v rfl
    rcases H.kind v with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
      simp only [Matrix.cons_val, le_min_iff]
    · obtain ⟨a, b⟩ := C_bound H N h
      constructor <;> linarith
    · obtain ⟨a, b⟩ := J_bound H N h
      constructor <;> linarith
    · obtain ⟨a, b, c⟩ := pair_bound H N H.nr₀ hM₀ (fun p _ h h' => h (mem_inter.1 h').2) h
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨a, b, c⟩ := pair_bound H N H.nr₁ hM₁ (fun p _ h h' => h (mem_inter.1 h').1) h
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨a, b⟩ := S_bound H N h
      constructor <;> linarith)
  rw [Fin.sum_univ_five] at h1
  simp only [Matrix.cons_val] at h1
  have hw := H.hw
  have hw1 : n0 + n1 + 2 * nj + 3 * L + 35 ≤ m := by
    have h4 : (2 * (n0 + n1) + 4 * nj : ℚ) ≤ M₀.card + M₁.card := by linarith
    have : 2 * (n0 + n1) + 4 * nj ≤ M₀.card + M₁.card := by exact_mod_cast h4
    omega
  have p0 : (0 : ℚ) ≤ n0 := by positivity
  have p1 : (0 : ℚ) ≤ n1 := by positivity
  set F0 : ℚ := min (-2) (min (2 * n1 + nj + ns + 4 * lam + 3 * L + 18 - m) (2 * (k - 2) + 18 - m)) with e0
  set F1 : ℚ := min (-2) (min (2 * n0 + nj + ns + 4 * lam + 3 * L + 18 - m) (2 * (k - 2) + 18 - m)) with e1
  have c0 := mul_le_mul_of_nonneg_left (show F0 ≤ -2 from min_le_left _ _) p0
  have c1 := mul_le_mul_of_nonneg_left (show F1 ≤ -2 from min_le_left _ _) p1
  have c0' := mul_le_mul_of_nonneg_left (show F0 ≤ _ from (min_le_right _ _).trans (min_le_left _ _)) p0
  have c1' := mul_le_mul_of_nonneg_left (show F1 ≤ _ from (min_le_right _ _).trans (min_le_left _ _)) p1
  have c0'' := mul_le_mul_of_nonneg_left (show F0 ≤ _ from (min_le_right _ _).trans (min_le_right _ _)) p0
  have c1'' := mul_le_mul_of_nonneg_left (show F1 ≤ _ from (min_le_right _ _).trans (min_le_right _ _)) p1
  have h5 : (0 : ℚ) ≤ nj * 5 := by positivity
  have h2 := arith_wide (p := n0 + n1) (nj := nj) (ns := ns) (lam := lam) (L := L) (m := m)
    (T := n0 * F0 + n1 * F1) (FJ := min (2 * L + 3 + ns + 4 * lam) (3 * (k - 3) + 27 - m))
    (FS := min (-m / 2) (k + 8 - m))
    (FC := min (4 * L + 26 + 2 * ns - (n0 + n1) / 2 - nj) (4 * (k - 4) + 36 - m))
    H.hm H.hL28 H.hL hJ hc (by omega) hw1 (by push_cast; linarith)
    (by push_cast; nlinarith [sq_nonneg (n0 - n1 : ℚ)]) (by push_cast; linarith)
    (min_le_left _ _) ((min_le_right _ _).trans (le_of_eq (by push_cast; linarith))) (min_le_left _ _)
    ((min_le_right _ _).trans (le_of_eq (by push_cast; linarith)))
    ((min_le_left _ _).trans (le_of_eq (by push_cast; linarith)))
    ((min_le_right _ _).trans (le_of_eq (by push_cast; linarith)))
  linarith

end

end ReflCore
