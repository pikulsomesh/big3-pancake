import ReflCells45.Arith2
import ReflFine.Blocks

/-! What a part with three or more bags can lose. -/

namespace ReflCells45

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open ReflFine hiding Sy hh ff al
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

/-- the loss of a part with three or more bags -/
noncomputable def hh (m W : ℕ) (N : Normal (ta tr bag)) (Y : N.P) : ℚ :=
  1 / W * tt N Y + cQ N Y - cL N Y - m * ((sz N Y : ℚ) - 2)

/-- the share of a point -/
noncomputable def ff (m W : ℕ) (N : Normal (ta tr bag)) (p : P) : ℚ := lq N p / 2 + 1 / W * lr N p

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) (N : Normal (ta tr bag))
include H

lemma deg_split (p : P) : lq N p + lr N p + un tr bag p = m := by
  rw [lq, lr, card_filter_add_card_filter_not, card_Lu, H.deg]

lemma nine : (41 : ℚ) ≤ m ∧ (0 : ℚ) ≤ 1 / 2 - 1 / W ∧ (0 : ℚ) ≤ 1 / W := by
  obtain ⟨h1, -, -, -, h2, -⟩ := H.ok.nums
  refine ⟨by exact_mod_cast h1, ?_, by positivity⟩
  have h3 : (3 : ℚ) ≤ W := by exact_mod_cast h2
  have : (1 / W : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- The loss as a sum over the bags. -/
lemma hh_le (Y : N.P) : hh m W N Y ≤ 2 * m +
    ∑ v ∈ univ.filter (fun v => N.π v = Y), (∑ p ∈ fb bag v, ff m W N p - m) := by
  obtain ⟨h1, h2⟩ := lr_sum N H.card3 Y
  rw [sum_sub_distrib, ← sum_pts N Y, sum_const, nsmul_eq_mul, hh]
  change _ ≤ 2 * (m : ℚ) + (_ - (sz N Y : ℚ) * m)
  simp only [ff]
  rw [sum_add_distrib, ← mul_sum, ← sum_div, h1, h2]
  have h6 : (0 : ℚ) ≤ 1 / W * (3 * cE N Y + cL N Y) := by positivity
  have h7 : (0 : ℚ) ≤ cL N Y := by positivity
  linarith

lemma ff_eq (p : P) : ff m W N p = (1 / 2 - 1 / W) * lq N p + (m - un tr bag p) / W := by
  have h1 : (lq N p + lr N p + un tr bag p : ℚ) = m := by exact_mod_cast deg_split H N p
  have h2 : (lr N p : ℚ) = m - un tr bag p - lq N p := by linarith
  rw [ff, h2]; ring

lemma ff_sat (p : P) : ff m W N p ≤ (m - un tr bag p) / 2 := by
  have h1 : (lq N p + lr N p + un tr bag p : ℚ) = m := by exact_mod_cast deg_split H N p
  have h2 := mul_nonneg (nine H).2.1 (Nat.cast_nonneg (α := ℚ) (lr N p))
  rw [ff]; linarith

/-- bounds for the lines in the part and for the lines that are not usable -/
lemma ff_low (p : P) {x y : ℚ} (h : (lq N p : ℚ) ≤ x) (h' : y ≤ un tr bag p) :
    ff m W N p ≤ (1 / 2 - 1 / W) * x + (m - y) / W := by
  rw [ff_eq H]
  have h2 := mul_le_mul_of_nonneg_left h (nine H).2.1
  have h3 : (m - un tr bag p : ℚ) / W ≤ (m - y) / W := by gcongr
  linarith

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

lemma k_bound (v : V) {y : ℚ} (hy : ∀ p ∈ fb bag v, y ≤ un tr bag p) : ∑ p ∈ fb bag v, ff m W N p ≤
    (fb bag v).card * ((1 / 2 - 1 / W) * (2 * ((pts N (N.π v)).card - (fb bag v).card)) + (m - y) / W) := by
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp => ?_
  refine ff_low H N p ?_ (hy p hp)
  have h2 : (lq N p + 2 * (fb bag v).card : ℚ) ≤ 2 * (pts N (N.π v)).card := by
    exact_mod_cast lq_k H N hp
  linarith

lemma two_un {p : P} (h0 : p ∈ M₀ ∪ M₁) (h1 : p ∉ M₀ ∩ M₁) : (2 : ℚ) ≤ un tr bag p := by
  rw [un_eq p H.card3]; exact_mod_cast (H.mt p h0 h1).trans (Nat.le_add_right _ _)

lemma un_two {p : P} (h0 : p ∈ M₀ ∪ M₁) (h1 : p ∉ M₀ ∩ M₁) : ff m W N p ≤ (m - 2) / 2 := by
  have h2 := ff_sat H N p
  have h3 := two_un H h0 h1
  linarith

omit H in
lemma pole_cn {Y : N.P} {p : P} (h : pa N p = Y) (h0 : bag p = bag P₀) : 1 ≤ cn N L M₀ M₁ P₀ Y 0 :=
  card_pos.2 ⟨bag p, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, by rw [h0, kd, if_pos rfl]⟩⟩

/-- A pair, by the lines of its two points. -/
lemma pair_bound {M M' : Finset P} {Q : P} (hQ : bag Q = bag P₀) (hnr : ∀ p ∈ M, uln tr bag M p + 2 ≤ 2 * L)
    (hpr : ∀ p q, p ∈ M → p ∉ M' → q ∈ M → q ∉ M' → p ≠ q → bag p = bag q → ∀ X, Q ∉ X →
      lnk tr X p + lnk tr X q + 2 ≤ 2 * X.card + 2 * L)
    (hM : M ⊆ M₀ ∪ M₁) (hJ : ∀ p ∈ M, p ∉ M' → p ∉ M₀ ∩ M₁) {v : V} (h : TW tr bag L M M' v) :
    ∑ p ∈ fb bag v, ff m W N p ≤ m - 2 ∧
    ∑ p ∈ fb bag v, ff m W N p ≤ (1 / 2 - 1 / W) * (2 * (pts N (N.π v) \ M).card + 6 * (L - 1) +
      2 * cn N L M₀ M₁ P₀ (N.π v) 0) + (2 * m - 4) / W ∧
    ∑ p ∈ fb bag v, ff m W N p ≤ (1 / 2 - 1 / W) * (4 * ((pts N (N.π v)).card - 2)) + (2 * m - 4) / W := by
  obtain ⟨x, x', hne, a1, a2, b1, b2, e, hl⟩ := h
  have u1 := two_un H (hM a1) (hJ x a1 a2)
  have u2 := two_un H (hM b1) (hJ x' b1 b2)
  refine ⟨?_, ?_, ?_⟩
  · rw [e, sum_pair hne]
    have := un_two H N (hM a1) (hJ x a1 a2)
    have := un_two H N (hM b1) (hJ x' b1 b2)
    linarith
  · have hx : bag x = v := mem_fb.1 (by rw [e]; simp)
    have hx' : bag x' = v := mem_fb.1 (by rw [e]; simp)
    rw [e, sum_pair hne]
    have h1 := ff_low H N x le_rfl u1
    have h2 := ff_low H N x' le_rfl u2
    have key : ∀ y ∈ M, bag y = v → lq N y + 2 ≤ 2 * L + lnk tr (pts N (N.π v) \ M) y := by
      intro y hy e
      have h3 := lq_le N y
      rw [pa, e] at h3
      have h4 : uln tr bag (pts N (N.π v)) y ≤ uln tr bag (M ∪ (pts N (N.π v) \ M)) y :=
        uln_mono fun q h1 _ => by
          by_cases h : q ∈ M
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_sdiff.2 ⟨h1, h⟩)
      have h5 := uln_union (tr := tr) (bag := bag) M (pts N (N.π v) \ M) y
      have h6 := uln_le (bag := bag) (tr := tr) (pts N (N.π v) \ M) y
      have h7 := hnr y hy
      omega
    have h3 := key x a1 hx
    have h4 := key x' b1 hx'
    have h5 : lnk tr (pts N (N.π v) \ M) x + lnk tr (pts N (N.π v) \ M) x' + 2 ≤
        2 * (pts N (N.π v) \ M).card + 2 * L + 2 * cn N L M₀ M₁ P₀ (N.π v) 0 := by
      by_cases hP : Q ∈ pts N (N.π v) \ M
      · have := hl (pts N (N.π v) \ M)
        have := pole_cn (L := L) (M₀ := M₀) (M₁ := M₁) N ((mem_pts N).1 (mem_sdiff.1 hP).1) hQ
        omega
      · have := hpr x x' a1 a2 b1 b2 hne (hx.trans hx'.symm) _ hP
        omega
    have h6 : (lq N x + lq N x' : ℚ) ≤ 2 * (pts N (N.π v) \ M).card + 6 * (L - 1) +
        2 * cn N L M₀ M₁ P₀ (N.π v) 0 := by
      have : (lq N x + lq N x' + 6 : ℚ) ≤ 2 * (pts N (N.π v) \ M).card + 6 * L +
        2 * cn N L M₀ M₁ P₀ (N.π v) 0 := by
        exact_mod_cast (by omega : lq N x + lq N x' + 6 ≤ 2 * (pts N (N.π v) \ M).card + 6 * L +
          2 * cn N L M₀ M₁ P₀ (N.π v) 0)
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (nine H).2.1
    have h8 : ((m - 2) / W + (m - 2) / W : ℚ) = (2 * m - 4) / W := by ring
    linarith
  · have h1 := k_bound H N v (y := 2) fun p hp => by
      rw [e, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    have h2 : (fb bag v).card = 2 := by rw [e, card_pair hne]
    rw [h2] at h1; push_cast at h1
    refine h1.trans (le_of_eq ?_); ring

/-- A bag with a point in both bands. -/
lemma J_bound {v : V} (h : TJ bag M₀ M₁ v) :
    ∑ p ∈ fb bag v, ff m W N p ≤ m - 2 + m / W +
      (1 / 2 - 1 / W) * (4 * L - 8 + 2 * (pts N (N.π v) \ (M₀ ∪ M₁)).card) ∧
    ∑ p ∈ fb bag v, ff m W N p ≤ (1 / 2 - 1 / W) * (6 * ((pts N (N.π v)).card - 3)) + 3 * m / W := by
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
    have h3 := ff_low H N y (x := 4 * L - 8 + 2 * (pts N (N.π v) \ (M₀ ∪ M₁)).card) (y := 0)
      (by linarith) (by positivity)
    rw [sub_zero] at h3
    linarith
  · have h1 := k_bound H N v (y := 0) fun p _ => by positivity
    have h2 : (fb bag v).card = 3 := by rw [e, card_insert_of_notMem n4, card_pair n3]
    rw [h2] at h1; push_cast at h1
    refine h1.trans (le_of_eq ?_); ring

lemma S_bound {v : V} (h : TS bag M₀ M₁ v) : ∑ p ∈ fb bag v, ff m W N p ≤ m / 2 ∧
    ∑ p ∈ fb bag v, ff m W N p ≤ (1 / 2 - 1 / W) * (2 * ((pts N (N.π v)).card - 1)) + m / W := by
  obtain ⟨x, -, -, e⟩ := h
  constructor
  · rw [e, sum_singleton]
    have h1 := ff_sat H N x
    have : (0 : ℚ) ≤ un tr bag x := by positivity
    linarith
  · have h1 := k_bound H N v (y := 0) fun p _ => by positivity
    rw [show (fb bag v).card = 1 by rw [e, card_singleton]] at h1
    rw [Nat.cast_one, one_mul, sub_zero] at h1; exact h1

/-- The special bag. -/
lemma C_bound {v : V} (h : fb bag v = C) :
    ∑ p ∈ fb bag v, ff m W N p ≤ m - (M₀.card + M₁.card) / 4 + 2 * (1 / 2 - 1 / W) * (4 * L - 4 +
      2 * ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card) + 2 * m / W ∧
    ∑ p ∈ fb bag v, ff m W N p ≤ (1 / 2 - 1 / W) * (8 * (pts N (N.π v) \ C).card) + 4 * m / W := by
  have hsub : fb bag v ⊆ pts N (N.π v) := fun q hq => (mem_pts N).2 (by rw [pa, mem_fb.1 hq])
  obtain ⟨m0, c0, w0⟩ := nine H
  have hmw : (0 : ℚ) ≤ m / W := by positivity
  have hL : (2 : ℚ) ≤ L := by exact_mod_cast H.ok.nums.2.2.1
  constructor
  · have hin : ∀ p ∈ C, bag p = v := fun p hp => mem_fb.1 (by rw [h]; exact hp)
    have h1 : P₁ ∈ C.erase P₀ := mem_erase.2 ⟨H.h01.symm, H.h1⟩
    rw [h, ← add_sum_erase _ _ H.h0, ← add_sum_erase _ _ h1]
    set R : ℚ := (1 / 2 - 1 / W) * (4 * L - 4 + 2 * ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card) + m / W with hR
    have hR0 : 0 ≤ R := by
      have : (0 : ℚ) ≤ 4 * L - 4 + 2 * ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card := by
        have : (0 : ℚ) ≤ ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card := by positivity
        linarith
      have := mul_nonneg c0 this
      linarith
    have h2 : ∑ p ∈ (C.erase P₀).erase P₁, ff m W N p ≤ ((C.erase P₀).erase P₁).card * R := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      obtain ⟨n1, hp⟩ := mem_erase.1 hp
      obtain ⟨n0, hp⟩ := mem_erase.1 hp
      have h4 := lq_le N p
      rw [pa, hin p hp] at h4
      have h5 : uln tr bag (pts N (N.π v)) p ≤
          uln tr bag ((M₀ ∪ M₁) ∪ ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C)) p := uln_mono fun q h1 h2 => by
        by_cases h : q ∈ M₀ ∪ M₁
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨h1, h⟩, fun h => h2
            ((hin q h).trans (hin p hp).symm)⟩)
      have h6 := uln_union (tr := tr) (bag := bag) (M₀ ∪ M₁) ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C) p
      have h7 := uln_le (tr := tr) (bag := bag) (M₀ ∪ M₁) p
      have h7' := H.low p hp n0 n1
      have h8 := (uln_le (bag := bag) ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C) p).trans (H.lnk_le' _ p)
      have h9 : (lq N p + 4 : ℚ) ≤ 4 * L + 2 * ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card := by
        exact_mod_cast (by omega : lq N p + 4 ≤ 4 * L + 2 * ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card)
      have h3 := ff_low H N p (x := 4 * L - 4 + 2 * ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card) (y := 0)
        (by linarith) (by positivity)
      rw [sub_zero] at h3
      exact h3
    have h3 : (((C.erase P₀).erase P₁).card : ℚ) ≤ 2 := by
      have := H.C4
      rw [card_erase_of_mem h1, card_erase_of_mem H.h0]
      exact_mod_cast (by omega : C.card - 1 - 1 ≤ 2)
    have h4 := mul_le_mul_of_nonneg_right h3 hR0
    have h5 := ff_sat H N P₀
    have h6 := ff_sat H N P₁
    have h7 : (M₀.card + M₁.card : ℚ) ≤ 2 * (un tr bag P₀ + un tr bag P₁) := by exact_mod_cast H.pole'
    have e : (2 * m / W : ℚ) = 2 * (m / W) := by ring
    rw [e]
    linarith
  · refine (k_bound H N v (y := 0) fun p _ => by positivity).trans ?_
    have h1 : ((fb bag v).card : ℚ) ≤ 4 := by rw [h]; exact_mod_cast H.C4
    have h2 : ((pts N (N.π v) \ C).card : ℚ) = (pts N (N.π v)).card - (fb bag v).card := by
      rw [← h, eq_sub_iff_add_eq]; exact_mod_cast card_sdiff_add_card_eq_card hsub
    rw [sub_zero, show (4 * m / W : ℚ) = 4 * (m / W) by ring, ← h2]
    have h3 : (0 : ℚ) ≤ (pts N (N.π v) \ C).card := by positivity
    have k1 := mul_le_mul_of_nonneg_right h1 (add_nonneg (mul_nonneg c0 (mul_nonneg zero_le_two h3)) hmw)
    refine k1.trans (le_of_eq ?_); ring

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
      M₀.card + M₁.card ∧
    ((pts N Y \ C).card : ℚ) ≤ 2 * cn N L M₀ M₁ P₀ Y 2 + 2 * cn N L M₀ M₁ P₀ Y 3 +
      3 * cn N L M₀ M₁ P₀ Y 1 + cn N L M₀ M₁ P₀ Y 4 := by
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · have h := size_le H N Y Cᶜ ![0, 3, 2, 2, 1]
      (by rw [inter_compl]; simp)
      (fun v h => (le _ _).trans (by rw [h.card.1]; norm_num))
      (fun v h => (le _ _).trans (by rw [h.card.1]; norm_num))
      (fun v h => (le _ _).trans (by rw [h.card.1]; norm_num))
      (fun v h => (le _ _).trans (by rw [h.card]; norm_num))
    rw [← sdiff_eq_inter_compl, Fin.sum_univ_five] at h
    simp only [Matrix.cons_val] at h
    linarith

/-- the loss that is allowed for the bags of a part -/
noncomputable def al (L m : ℕ) (M₀ M₁ : Finset P) (P₀ : P) (N : Normal (ta tr bag)) (Y : N.P) : ℚ :=
  cn N L M₀ M₁ P₀ Y 0 * cC m L + cn N L M₀ M₁ P₀ Y 1 * cT' m L +
    (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) * cP m L +
    if m < 2 * (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) then cB m L else 0

/-- **The loss of a part.** -/
theorem loss {Y : N.P} (h3 : 3 ≤ sz N Y) (hJ : cn N L M₀ M₁ P₀ Y 1 + 2 ≤ L) :
    hh m W N Y ≤ al L m M₀ M₁ P₀ N Y + bt m W := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := sizes H N Y
  have hc := cn0 H N Y
  have hz := sz_eq H N Y
  rw [Fin.sum_univ_five] at hz
  rw [hz] at h3
  refine (hh_le H N Y).trans ?_
  rw [al]
  obtain ⟨m0, c0, w0⟩ := nine H
  set n0 := cn N L M₀ M₁ P₀ Y 2 with hn0
  set n1 := cn N L M₀ M₁ P₀ Y 3 with hn1
  set nj := cn N L M₀ M₁ P₀ Y 1 with hnj
  set ns := cn N L M₀ M₁ P₀ Y 4 with hns
  set lam := cn N L M₀ M₁ P₀ Y 0 with hlam
  have hM₀ : M₀ ⊆ M₀ ∪ M₁ := subset_union_left
  have hM₁ : M₁ ⊆ M₀ ∪ M₁ := subset_union_right
  set d : ℚ := 1 / 2 - 1 / W with hd
  have hbP : bag P₁ = bag P₀ := by
    have := H.h1; rw [← H.fC] at this; exact mem_fb.1 this
  have h1 := sum_ki_le (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀) N Y
    (fun v => ∑ p ∈ fb bag v, ff m W N p - m)
    ![min (2 * d * (4 * L - 4 + 2 * ns) + 2 * m / W - (n0 + n1) / 2 - nj)
        (d * (8 * (2 * n0 + 2 * n1 + 3 * nj + ns)) + 4 * m / W - m),
      min (d * (4 * L - 8 + 2 * ns + 8 * lam) + m / W - 2)
        (d * (6 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 3)) + 3 * m / W - m),
      min (-2) (min (d * (2 * (2 * n1 + nj + ns + 4 * lam) + 6 * (L - 1) + 2 * lam) + (2 * m - 4) / W - m)
        (d * (4 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 2)) + (2 * m - 4) / W - m)),
      min (-2) (min (d * (2 * (2 * n0 + nj + ns + 4 * lam) + 6 * (L - 1) + 2 * lam) + (2 * m - 4) / W - m)
        (d * (4 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 2)) + (2 * m - 4) / W - m)),
      min (-m / 2) (d * (2 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 1)) + m / W - m)] (by
    rintro v rfl
    have mono : ∀ {x y : ℚ}, x ≤ y → d * x ≤ d * y := fun h => mul_le_mul_of_nonneg_left h c0
    rcases H.kind v with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
      simp only [Matrix.cons_val, le_min_iff]
    · obtain ⟨a, b⟩ := C_bound H N h
      rw [← hd] at a b
      constructor
      · have := mono (show (4 * L - 4 + 2 * ((pts N (N.π v) \ (M₀ ∪ M₁)) \ C).card : ℚ) ≤ 4 * L - 4 + 2 * ns by
          linarith)
        linarith
      · have := mono (show (8 * (pts N (N.π v) \ C).card : ℚ) ≤ 8 * (2 * n0 + 2 * n1 + 3 * nj + ns) by linarith)
        linarith
    · obtain ⟨a, b⟩ := J_bound H N h
      rw [← hd] at a b
      constructor
      · have := mono (show (4 * L - 8 + 2 * (pts N (N.π v) \ (M₀ ∪ M₁)).card : ℚ) ≤
          4 * L - 8 + 2 * ns + 8 * lam by linarith)
        linarith
      · have := mono (show (6 * ((pts N (N.π v)).card - 3) : ℚ) ≤
          6 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 3) by linarith)
        linarith
    · obtain ⟨a, b, c⟩ := pair_bound H N rfl H.nr₀ H.pr₀ hM₀ (fun p _ h h' => h (mem_inter.1 h').2) h
      rw [← hd] at b c
      have k1 := mono (show (2 * (pts N (N.π v) \ M₀).card + 6 * (L - 1) + 2 * lam : ℚ) ≤
        2 * (2 * n1 + nj + ns + 4 * lam) + 6 * (L - 1) + 2 * lam by linarith)
      have k2 := mono (show (4 * ((pts N (N.π v)).card - 2) : ℚ) ≤
        4 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 2) by linarith)
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨a, b, c⟩ := pair_bound H N hbP H.nr₁ H.pr₁ hM₁ (fun p _ h h' => h (mem_inter.1 h').1) h
      rw [← hd] at b c
      have k1 := mono (show (2 * (pts N (N.π v) \ M₁).card + 6 * (L - 1) + 2 * lam : ℚ) ≤
        2 * (2 * n0 + nj + ns + 4 * lam) + 6 * (L - 1) + 2 * lam by linarith)
      have k2 := mono (show (4 * ((pts N (N.π v)).card - 2) : ℚ) ≤
        4 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 2) by linarith)
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨a, b⟩ := S_bound H N h
      rw [← hd] at b
      constructor
      · linarith
      · have := mono (show (2 * ((pts N (N.π v)).card - 1) : ℚ) ≤
          2 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 1) by linarith)
        linarith)
  rw [Fin.sum_univ_five] at h1
  simp only [Matrix.cons_val] at h1
  have h2 := arith (n0 := n0) (n1 := n1) (nj := nj) (ns := ns) (lam := lam) H.ok hJ hc (by omega)
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _) (min_le_left _ _)
    (min_le_right _ _)
  linarith

end

end ReflCells45
