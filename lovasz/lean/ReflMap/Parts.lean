import ReflMap.Sys

/-! What a part with three or more bags can lose. -/

namespace ReflMap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

/-- the usable lines at `p` with two points in the part of `p` -/
noncomputable def lq (N : Normal (ta tr bag)) (p : P) : ℕ :=
  ((Lu tr bag p).filter fun t => ct N (pa N p) t = 2).card
/-- the other usable lines at `p` -/
noncomputable def lr (N : Normal (ta tr bag)) (p : P) : ℕ :=
  ((Lu tr bag p).filter fun t => ¬ ct N (pa N p) t = 2).card

/-- the points of `Y` that are alone in their bag -/
noncomputable def sg' (C M₀ M₁ : Finset P) (N : Normal (ta tr bag)) (Y : N.P) : Finset P :=
  (pts N Y).filter fun p => p ∉ C ∧ p ∉ M₀ ∪ M₁
/-- the points of `Y` in exactly one of `M₀`, `M₁` -/
noncomputable def wp (M₀ M₁ : Finset P) (N : Normal (ta tr bag)) (Y : N.P) : Finset P :=
  (pts N Y).filter fun p => p ∈ M₀ ∪ M₁ ∧ p ∉ M₀ ∩ M₁
/-- the points of `Y` in both -/
noncomputable def jp (M₀ M₁ : Finset P) (N : Normal (ta tr bag)) (Y : N.P) : Finset P :=
  (pts N Y).filter fun p => p ∈ M₀ ∩ M₁

/-- a weight with sum 2 on each bag -/
noncomputable def om (C M₀ M₁ : Finset P) (P₀ : P) (p : P) : ℕ :=
  if p ∈ C then (if p = P₀ then 2 else 0) else if p ∈ M₀ ∩ M₁ then 0 else if p ∈ M₀ ∪ M₁ then 1 else 2

/-- the loss of a part with three or more bags -/
noncomputable def hh (m : ℕ) (N : Normal (ta tr bag)) (Y : N.P) : ℚ :=
  40 / m * tt N Y + cQ N Y - cL N Y - m * ((sz N Y : ℚ) - 2)

section
variable (H : Sys tr bag C M₀ M₁ P₀ P₁ m L) (N : Normal (ta tr bag))
include H

lemma tc : ∀ t, (ta tr bag t).card = 3 := ta_card H.card3

lemma om_bag (v : V) : ∑ p ∈ univ.filter (fun p => bag p = v), om C M₀ M₁ P₀ p = 2 := by
  obtain ⟨x, rfl⟩ := H.surj v
  by_cases h1 : x ∈ C
  · have e : univ.filter (fun p => bag p = bag x) = C := by
      ext p; simp [H.bagC x h1 p]
    rw [e, ← add_sum_erase _ _ H.h0, sum_eq_zero fun p hp => by
      rw [om, ite_eq_left (mem_of_mem_erase hp), ite_eq_right (ne_of_mem_erase hp)], om, ite_eq_left H.h0,
      ite_eq_left rfl, add_zero]
  have hC : ∀ p, bag p = bag x → p ∉ C := fun p e hp => h1 ((H.bagC p hp x).1 e.symm)
  by_cases h2 : x ∈ M₀ ∪ M₁
  · have h3 := H.bagW x h2
    rw [← h3, ← filter_notMem_eq_sdiff, card_filter]
    refine sum_congr rfl fun p hp => ?_
    have e := (mem_filter.1 hp).2
    rw [om, ite_eq_right (hC p e)]
    by_cases h4 : p ∈ M₀ ∩ M₁
    · simp [h4]
    · have h5 : p ∈ M₀ ∪ M₁ := by
        by_contra h5
        rw [mem_union, not_or] at h5
        exact h5.elim fun h6 h7 => by
          have := H.sg p x (hC p e) h6 h7 e.symm
          rw [this, mem_union] at h2; exact h2.elim h6 h7
      rw [ite_eq_right h4, ite_eq_left h5, ite_eq_left h4]
  · have h2' := h2
    rw [mem_union, not_or] at h2'
    have e : univ.filter (fun p => bag p = bag x) = {x} := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => H.sg x p h1 h2'.1 h2'.2 h, fun h => by rw [h]⟩
    rw [e, sum_singleton, om, ite_eq_right h1, ite_eq_right (fun h => h2 (mem_union_left _ (mem_inter.1 h).1)),
      ite_eq_right h2]

lemma om_sum (Y : N.P) : ∑ p ∈ pts N Y, om C M₀ M₁ P₀ p = 2 * sz N Y := by
  have h : pts N Y = (univ.filter fun v => N.π v = Y).biUnion fun v => univ.filter fun p => bag p = v := by
    ext p
    simp only [mem_pts, pa, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨v, h, rfl⟩; exact h⟩
  rw [h, sum_biUnion]
  · rw [sum_congr rfl fun v _ => om_bag H v, sum_const, smul_eq_mul, mul_comm, sz]
  · intro v _ w _ hvw
    exact disjoint_left.2 fun p h1 h2 => hvw ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)

lemma deg_split (p : P) : (lq N p + lr N p + un tr bag p : ℕ) = m := by
  rw [lq, lr, card_filter_add_card_filter_not, card_Lu, H.deg]

omit H in
lemma lr_sum (h3 : ∀ t, (tr t).card = 3) (Y : N.P) :
    (∑ p ∈ pts N Y, (lr N p : ℚ)) = 3 * cE N Y + cL N Y + tt N Y ∧
    (∑ p ∈ pts N Y, (lq N p : ℚ)) = 2 * cQ N Y := by
  have h1 := dc N Y fun _ => 1
  have h2 := dc N Y fun t => if ct N Y t = 2 then 1 else 0
  have h4 : (∑ t, (ct N Y t : ℚ) * if ct N Y t = 2 then 1 else 0) = 2 * cQ N Y := by
    rw [cQ]; push_cast; rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [h]; norm_num
    · simp
  have h5 : ∀ p ∈ pts N Y, (lq N p : ℚ) = ∑ t ∈ Lu tr bag p, if ct N Y t = 2 then 1 else 0 := by
    intro p hp
    rw [lq, (mem_pts N).1 hp, card_filter]; push_cast; rfl
  have h6 : ∀ p ∈ pts N Y, (lr N p : ℚ) + lq N p = ∑ t ∈ Lu tr bag p, 1 := by
    intro p hp
    rw [sum_const, nsmul_eq_mul, mul_one, lq, lr, add_comm]
    exact_mod_cast card_filter_add_card_filter_not _
  have h7 : (∑ p ∈ pts N Y, (lq N p : ℚ)) = 2 * cQ N Y := by rw [sum_congr rfl h5, ← h2, h4]
  refine ⟨?_, h7⟩
  have h8 := sum_congr rfl h6
  rw [sum_add_distrib, h7, ← h1] at h8
  have h9 := split_deg (ta_card h3) N Y
  have h9' : (∑ t, (ct N Y t : ℚ) * 1) = 2 * cQ N Y + 3 * cE N Y + cL N Y + tt N Y := by
    simp only [mul_one]; exact_mod_cast h9
  rw [h9'] at h8
  linarith

/-- The loss as a sum over the points. -/
lemma hh_le (Y : N.P) : hh m N Y ≤ 2 * m + ∑ p ∈ pts N Y,
    ((m - un tr bag p : ℚ) / 2 - (1 / 2 - 40 / m) * lr N p - m / 2 * om C M₀ M₁ P₀ p) := by
  obtain ⟨h1, h2⟩ := lr_sum N H.card3 Y
  have h3 : (∑ p ∈ pts N Y, (om C M₀ M₁ P₀ p : ℚ)) = 2 * sz N Y := by exact_mod_cast om_sum H N Y
  have h4 : ∀ p ∈ pts N Y, (m - un tr bag p : ℚ) / 2 - (1 / 2 - 40 / m) * lr N p - m / 2 * om C M₀ M₁ P₀ p =
      1 / 2 * lq N p + 40 / m * lr N p - m / 2 * om C M₀ M₁ P₀ p := by
    intro p _
    have h5 : (lq N p + lr N p + un tr bag p : ℚ) = m := by exact_mod_cast deg_split H N p
    linear_combination (-1 / 2 : ℚ) * h5
  rw [sum_congr rfl h4, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h1, h2, h3, hh]
  have h6 : (0 : ℚ) ≤ 40 / m * (3 * cE N Y + cL N Y) := by positivity
  have h7 : (0 : ℚ) ≤ cL N Y := by positivity
  linarith

lemma lq_le (p : P) : lq N p ≤ lnk tr (pts N (pa N p)) p := by
  refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) fun t _ t' _ h => Subtype.ext h
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  have h1 := (mem_filter.1 h1).2
  rw [ct_eq] at h2
  have h2' : 1 < ((tr t.1).filter fun q => pa N q = pa N p).card := by omega
  obtain ⟨q, hq, hne⟩ := exists_mem_ne h2' p
  obtain ⟨h3, h4⟩ := mem_filter.1 hq
  exact mem_filter.2 ⟨mem_At.2 h1, q, h3, hne, (mem_pts N).2 h4⟩

/-- The neighbours in the part of `p`. -/
lemma lq_le' {Y : N.P} {p : P} (hp : pa N p = Y) :
    lq N p ≤ 8 + 2 * (sg' C M₀ M₁ N Y).card + lnk tr ((M₀ ∪ M₁).filter fun q => q ∈ pts N Y) p := by
  refine (lq_le H N p).trans ?_
  rw [hp]
  have h1 : pts N Y ⊆ (C ∪ sg' C M₀ M₁ N Y) ∪ (M₀ ∪ M₁).filter fun q => q ∈ pts N Y := by
    intro q hq
    by_cases h1 : q ∈ C
    · simp [h1]
    by_cases h2 : q ∈ M₀ ∪ M₁
    · exact mem_union_right _ (mem_filter.2 ⟨h2, hq⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hq, h1, h2⟩))
  have h2 := H.lnk_le C p
  have h3 := H.lnk_le (sg' C M₀ M₁ N Y) p
  have h4 := card_le_card (erase_subset p C)
  have h5 := card_le_card (erase_subset p (sg' C M₀ M₁ N Y))
  have h6 := H.C4
  have := (lnk_mono (tr := tr) h1 p).trans ((lnk_union _ _ p).trans (Nat.add_le_add_right (lnk_union _ _ p) _))
  omega

lemma lq_J {Y : N.P} {p : P} (hp : pa N p = Y) (hJ : p ∈ M₀ ∩ M₁ ∨ p ∈ C ∧ p ≠ P₀ ∧ p ≠ P₁) :
    lq N p ≤ 8 + 2 * (sg' C M₀ M₁ N Y).card + 4 * L := by
  refine (lq_le' H N hp).trans (Nat.add_le_add_left ?_ _)
  refine (lnk_mono (filter_subset _ _) p).trans ?_
  rcases hJ with h | ⟨h1, h2, h3⟩
  · have h1 := H.nr₀ p (mem_inter.1 h).1
    have h2 := H.nr₁ p (mem_inter.1 h).2
    have := lnk_union (tr := tr) M₀ M₁ p
    omega
  · exact H.low p h1 h2 h3

lemma lq_W {Y : N.P} {p : P} (hp : pa N p = Y) :
    (p ∈ M₀ → lq N p ≤ 8 + 2 * (sg' C M₀ M₁ N Y).card + 2 * L + 2 * (M₁.filter fun q => q ∈ pts N Y).card) ∧
    (p ∈ M₁ → lq N p ≤ 8 + 2 * (sg' C M₀ M₁ N Y).card + 2 * L + 2 * (M₀.filter fun q => q ∈ pts N Y).card) := by
  have h1 := lq_le' H N hp
  rw [filter_union] at h1
  have h2 := lnk_union (tr := tr) (M₀.filter fun q => q ∈ pts N Y) (M₁.filter fun q => q ∈ pts N Y) p
  constructor
  · intro h
    have h3 := (lnk_mono (tr := tr) (filter_subset (fun q => q ∈ pts N Y) M₀) p).trans (H.nr₀ p h)
    have h4 := H.lnk_le (M₁.filter fun q => q ∈ pts N Y) p
    have h5 := card_le_card (erase_subset p (M₁.filter fun q => q ∈ pts N Y))
    omega
  · intro h
    have h3 := (lnk_mono (tr := tr) (filter_subset (fun q => q ∈ pts N Y) M₁) p).trans (H.nr₁ p h)
    have h4 := H.lnk_le (M₀.filter fun q => q ∈ pts N Y) p
    have h5 := card_le_card (erase_subset p (M₀.filter fun q => q ∈ pts N Y))
    omega

/-- The points of a part. -/
lemma pts_split (Y : N.P) (f : P → ℚ) : ∑ p ∈ pts N Y, f p =
    ∑ p ∈ sg' C M₀ M₁ N Y, f p + ∑ p ∈ wp M₀ M₁ N Y, f p + ∑ p ∈ jp M₀ M₁ N Y, f p +
      ∑ p ∈ (pts N Y).filter fun p => p ∈ C, f p := by
  simp only [sg', wp, jp, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h1 : p ∈ C
  · have := H.dis p h1
    simp [h1, this.1, this.2]
  · by_cases h2 : p ∈ M₀ <;> by_cases h3 : p ∈ M₁ <;> simp [h1, h2, h3]

lemma C_in (Y : N.P) : ((pts N Y).filter fun p => p ∈ C) = C ∨ ((pts N Y).filter fun p => p ∈ C) = ∅ := by
  by_cases h : ∃ p ∈ C, pa N p = Y
  · obtain ⟨p, h1, h2⟩ := h
    left; ext q
    simp only [mem_filter, mem_pts]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [← h2, pa, pa, (H.bagC p h1 q).2 h]
  · right
    refine filter_eq_empty_iff.2 fun p hp hC => h ⟨p, hC, (mem_pts N).1 hp⟩

/-- 1 if `C` is in the part -/
noncomputable def lam (C : Finset P) (N : Normal (ta tr bag)) (Y : N.P) : ℕ :=
  if ((pts N Y).filter fun p => p ∈ C) = ∅ then 0 else 1

/-- **The loss.** -/
theorem loss (Y : N.P) : hh m N Y ≤ 2 * m - m / 2 * (sg' C M₀ M₁ N Y).card
    - ∑ p ∈ sg' C M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - 40 / m) * lr N p)
    - ∑ p ∈ wp M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - 40 / m) * lr N p)
    + ((jp M₀ M₁ N Y).card + 2 * lam C N Y) * (44 + 2 * L + (sg' C M₀ M₁ N Y).card)
    - lam C N Y * ((M₀.card + M₁.card : ℚ) / 4) := by
  have hm : (800 : ℚ) ≤ m := by exact_mod_cast H.m8
  have ht : (40 / m : ℚ) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have ht0 : (0 : ℚ) ≤ 40 / m := by positivity
  have htm : (40 / m : ℚ) * m = 40 := by field_simp
  refine (hh_le H N Y).trans ?_
  rw [pts_split H N Y]
  set F := fun p => (m - un tr bag p : ℚ) / 2 - (1 / 2 - 40 / m) * lr N p - m / 2 * om C M₀ M₁ P₀ p with hF
  set σ : ℚ := (((sg' C M₀ M₁ N Y).card : ℕ) : ℚ)
  -- a point with few neighbours in the part
  have key : ∀ p ∈ pts N Y, (p ∈ M₀ ∩ M₁ ∨ p ∈ C ∧ p ≠ P₀ ∧ p ≠ P₁) → F p ≤ 44 + 2 * L + σ := by
    intro p hp hJ
    have h1 : (lq N p : ℚ) ≤ 8 + 2 * σ + 4 * L := by
      have := (Nat.cast_le (α := ℚ)).2 (lq_J H N ((mem_pts N).1 hp) hJ)
      push_cast at this; exact this
    have h5 : (lq N p + lr N p + un tr bag p : ℚ) = m := by exact_mod_cast deg_split H N p
    have h6 : (0 : ℚ) ≤ un tr bag p := by positivity
    have h7 : (0 : ℚ) ≤ lq N p := by positivity
    have h8 : (0 : ℚ) ≤ m / 2 * om C M₀ M₁ P₀ p := by positivity
    have h9 : (40 / m : ℚ) * lr N p ≤ 40 := by
      exact (mul_le_mul_of_nonneg_left (by linarith) ht0).trans htm.le
    have h10 : F p = 1 / 2 * lq N p + 40 / m * lr N p - m / 2 * om C M₀ M₁ P₀ p := by
      simp only [hF]; linear_combination (-1 / 2 : ℚ) * h5
    rw [h10]; linarith
  have e1 : ∑ p ∈ sg' C M₀ M₁ N Y, F p = - (m / 2 * σ) -
      ∑ p ∈ sg' C M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - 40 / m) * lr N p) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    have : -(m / 2 * σ) = ∑ p ∈ sg' C M₀ M₁ N Y, (-(m / 2) : ℚ) := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [this]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    have : om C M₀ M₁ P₀ p = 2 := by
      rw [om, ite_eq_right h1, ite_eq_right (fun h => h2 (mem_union_left _ (mem_inter.1 h).1)), ite_eq_right h2]
    simp only [hF, this]; push_cast; ring
  have e2 : ∑ p ∈ wp M₀ M₁ N Y, F p =
      - ∑ p ∈ wp M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - 40 / m) * lr N p) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    have h3 : p ∉ C := fun h => by
      have := H.dis p h; rw [mem_union] at h1; exact h1.elim this.1 this.2
    have : om C M₀ M₁ P₀ p = 1 := by rw [om, ite_eq_right h3, ite_eq_right h2, ite_eq_left h1]
    simp only [hF, this]; push_cast; ring
  have e3 : ∑ p ∈ jp M₀ M₁ N Y, F p ≤ (jp M₀ M₁ N Y).card * (44 + 2 * L + σ) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p hp => key p (mem_filter.1 hp).1 (Or.inl (mem_filter.1 hp).2)
  have e4 : ∑ p ∈ (pts N Y).filter fun p => p ∈ C, F p ≤
      2 * lam C N Y * (44 + 2 * L + σ) - lam C N Y * ((M₀.card + M₁.card : ℚ) / 4) := by
    rcases C_in H N Y with h | h
    · have hC : C ≠ ∅ := ne_empty_of_mem H.h0
      have hl : lam C N Y = 1 := by rw [lam, h, ite_eq_right hC]
      rw [hl, h]
      have hin : ∀ p ∈ C, p ∈ pts N Y := fun p hp => by rw [← h] at hp; exact (mem_filter.1 hp).1
      have h1 : P₁ ∈ C.erase P₀ := mem_erase.2 ⟨H.h01.symm, H.h1⟩
      rw [← add_sum_erase _ _ H.h0, ← add_sum_erase _ _ h1]
      have h2 : ∑ p ∈ (C.erase P₀).erase P₁, F p ≤ ((C.erase P₀).erase P₁).card * (44 + 2 * L + σ) := by
        rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun p hp => ?_
        obtain ⟨h3, h4⟩ := mem_erase.1 hp
        obtain ⟨h4, h5⟩ := mem_erase.1 h4
        exact key p (hin p h5) (Or.inr ⟨h5, h4, h3⟩)
      have h3 : (((C.erase P₀).erase P₁).card : ℚ) ≤ 2 := by
        have := H.C4
        rw [card_erase_of_mem h1, card_erase_of_mem H.h0]
        exact_mod_cast (by omega : C.card - 1 - 1 ≤ 2)
      have h4 : F P₀ + F P₁ ≤ - ((M₀.card + M₁.card : ℚ) / 4) := by
        have h5 : (M₀.card + M₁.card : ℚ) ≤ 2 * (un tr bag P₀ + un tr bag P₁) := by exact_mod_cast H.pole'
        have o0 : om C M₀ M₁ P₀ P₀ = 2 := by rw [om, ite_eq_left H.h0, ite_eq_left rfl]
        have o1 : om C M₀ M₁ P₀ P₁ = 0 := by rw [om, ite_eq_left H.h1, ite_eq_right H.h01.symm]
        have k0 : 0 ≤ (1 / 2 - 40 / m : ℚ) * lr N P₀ := mul_nonneg (by linarith) (by positivity)
        have k1 : 0 ≤ (1 / 2 - 40 / m : ℚ) * lr N P₁ := mul_nonneg (by linarith) (by positivity)
        simp only [hF, o0, o1]; push_cast; linarith
      have h5 := mul_le_mul_of_nonneg_right h3 (show (0 : ℚ) ≤ 44 + 2 * L + σ by positivity)
      push_cast; linarith
    · rw [h, lam, ite_eq_left h]; simp
  rw [e1, e2]
  linarith

end

end ReflMap
