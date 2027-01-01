import ReflMap.Parts

/-! A part that loses something contains almost `m` of the points of `M₀` and `M₁`. -/

namespace ReflMap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

section
variable (H : Sys tr bag C M₀ M₁ P₀ P₁ m L) (N : Normal (ta tr bag))
include H

/-- The size of a bag. -/
lemma bag_card (v : V) : (univ.filter fun p => bag p = v).card ≤ 3 + if v = bag P₀ then 1 else 0 := by
  obtain ⟨x, rfl⟩ := H.surj v
  by_cases h1 : x ∈ C
  · have e : univ.filter (fun p => bag p = bag x) = C := by
      ext p; simp [H.bagC x h1 p]
    rw [e, ite_eq_left ((H.bagC x h1 P₀).2 H.h0).symm]; exact H.C4
  refine le_trans ?_ (Nat.le_add_right _ _)
  by_cases h2 : x ∈ M₀ ∪ M₁
  · have h3 := H.bagW x h2
    have h4 : ((univ.filter fun p => bag p = bag x) ∩ (M₀ ∩ M₁)).card ≤ 1 := by
      rw [card_le_one]
      intro p hp q hq
      obtain ⟨h5, h6⟩ := mem_inter.1 hp
      obtain ⟨h7, h8⟩ := mem_inter.1 hq
      exact H.bagJ p h6 q h8 ((mem_filter.1 h5).2.trans (mem_filter.1 h7).2.symm)
    have := card_inter_add_card_sdiff (univ.filter fun p => bag p = bag x) (M₀ ∩ M₁)
    omega
  · rw [mem_union, not_or] at h2
    have e : univ.filter (fun p => bag p = bag x) = {x} := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => H.sg x p h1 h2.1 h2.2 h, fun h => by rw [h]⟩
    rw [e]; simp

lemma pts_card (Y : N.P) : (pts N Y).card ≤ 3 * sz N Y + 1 := by
  have h : pts N Y = (univ.filter fun v => N.π v = Y).biUnion fun v => univ.filter fun p => bag p = v := by
    ext p
    simp only [mem_pts, pa, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨v, h, rfl⟩; exact h⟩
  rw [h]
  refine card_biUnion_le.trans ((sum_le_sum fun v _ => bag_card H v).trans ?_)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_ite_eq']
  exact Nat.add_le_add_left (by split_ifs <;> omega) _

/-- The number of bags in a part. -/
lemma sz_le (Y : N.P) : 2 * sz N Y ≤ 2 * (sg' C M₀ M₁ N Y).card + (wp M₀ M₁ N Y).card + 2 := by
  have h1 : (∑ p ∈ pts N Y, (om C M₀ M₁ P₀ p : ℚ)) = 2 * sz N Y := by exact_mod_cast om_sum H N Y
  rw [pts_split H N Y] at h1
  have e1 : ∑ p ∈ sg' C M₀ M₁ N Y, (om C M₀ M₁ P₀ p : ℚ) ≤ 2 * (sg' C M₀ M₁ N Y).card := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p _ => ?_
    unfold om; split_ifs <;> norm_num
  have e2 : ∑ p ∈ wp M₀ M₁ N Y, (om C M₀ M₁ P₀ p : ℚ) ≤ (wp M₀ M₁ N Y).card := by
    rw [← mul_one ((wp M₀ M₁ N Y).card : ℚ), ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    have h3 : p ∉ C := fun h => by
      have := H.dis p h; rw [mem_union] at h1; exact h1.elim this.1 this.2
    rw [om, ite_eq_right h3, ite_eq_right h2, ite_eq_left h1]; norm_num
  have e3 : ∑ p ∈ jp M₀ M₁ N Y, (om C M₀ M₁ P₀ p : ℚ) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have h2 := (mem_filter.1 hp).2
    have h3 : p ∉ C := fun h => (H.dis p h).1 (mem_inter.1 h2).1
    rw [om, ite_eq_right h3, ite_eq_left h2]; norm_num
  have e4 : ∑ p ∈ (pts N Y).filter fun p => p ∈ C, (om C M₀ M₁ P₀ p : ℚ) ≤ 2 := by
    refine (sum_le_sum (g := fun p => if p = P₀ then (2 : ℚ) else 0) fun p hp => ?_).trans ?_
    · rw [om, ite_eq_left (mem_filter.1 hp).2]; split_ifs <;> norm_num
    · rw [sum_ite_eq']; split_ifs <;> norm_num
  have : (2 * sz N Y : ℚ) ≤ 2 * (sg' C M₀ M₁ N Y).card + (wp M₀ M₁ N Y).card + 2 := by linarith
  exact_mod_cast this

/-- A small part loses nothing. -/
lemma few {Y : N.P} (h3 : 3 ≤ sz N Y) (h8 : sz N Y ≤ 8) : hh m N Y ≤ 0 := by
  have hm : (800 : ℚ) ≤ m := by exact_mod_cast H.m8
  obtain ⟨h1, h2⟩ := lr_sum N H.card3 Y
  have k := pts_card H N Y
  have k' : ((pts N Y).card : ℚ) ≤ 3 * sz N Y + 1 := by exact_mod_cast k
  have a1 : (∑ p ∈ pts N Y, (lr N p : ℚ)) ≤ (pts N Y).card * m := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => by exact_mod_cast (by have := deg_split H N p; omega : lr N p ≤ m)
  have a2 : (∑ p ∈ pts N Y, (lq N p : ℚ)) ≤ (pts N Y).card * (2 * (pts N Y).card) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    have h5 := (lq_le H N p).trans (H.lnk_le _ p)
    rw [(mem_pts N).1 hp] at h5
    exact_mod_cast h5.trans (Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _)))
  rw [h1] at a1
  rw [h2] at a2
  have hE : (0 : ℚ) ≤ cE N Y := by positivity
  have hL : (0 : ℚ) ≤ cL N Y := by positivity
  have a3 : (40 / m : ℚ) * tt N Y ≤ 40 * (pts N Y).card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  rw [hh]
  have k0 : (0 : ℚ) ≤ (pts N Y).card := by positivity
  generalize ((pts N Y).card : ℚ) = c at *
  generalize sz N Y = z at *
  have a4 : c * c ≤ (3 * z + 1) * (3 * z + 1) := mul_le_mul k' k' k0 (by positivity)
  interval_cases z <;> push_cast at * <;> linarith

lemma facs : (0 : ℚ) < m ∧ (40 / m : ℚ) ≤ 1 / 20 ∧
    4 * ((L + 2 : ℚ) * (44 + 2 * L)) ≤ m ∧ (L + 2 : ℚ) * 8 ≤ m ∧ (24 * L + 156 : ℚ) ≤ m := by
  have hm : (800 : ℚ) ≤ m := by exact_mod_cast H.m8
  have h1 : (8 * (L * L) + 192 * L + 352 : ℚ) ≤ m := by exact_mod_cast H.mL
  have h2 : (0 : ℚ) ≤ L := by positivity
  have h3 : (0 : ℚ) ≤ (L : ℚ) * L := by positivity
  refine ⟨by linarith, ?_, by linarith, by linarith, by linarith⟩
  rw [div_le_iff₀ (by linarith)]; linarith

/-- The share of `J` and of the special bag. -/
lemma jl_le (Y : N.P) : (jp M₀ M₁ N Y).card ≤ L ∧ lam C N Y ≤ 1 := by
  refine ⟨(card_le_card fun p hp => (mem_filter.1 hp).2).trans H.cJ, ?_⟩
  unfold lam; split_ifs <;> omega

lemma jl_le' (Y : N.P) : ((jp M₀ M₁ N Y).card + 2 * lam C N Y : ℚ) * (44 + 2 * L + (sg' C M₀ M₁ N Y).card) ≤
    m / 4 + m / 8 * (sg' C M₀ M₁ N Y).card := by
  obtain ⟨-, -, f1, f2, -⟩ := facs H
  obtain ⟨h1, h2⟩ := jl_le H N Y
  have h3 : ((jp M₀ M₁ N Y).card + 2 * lam C N Y : ℚ) ≤ L + 2 := by
    exact_mod_cast (by omega : (jp M₀ M₁ N Y).card + 2 * lam C N Y ≤ L + 2)
  have h4 : (0 : ℚ) ≤ (sg' C M₀ M₁ N Y).card := by positivity
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
  have := mul_le_mul_of_nonneg_right f2 h4
  linarith

/-- The lines at the points of `M₀` and `M₁` in a part. -/
lemma lq_sum (Y : N.P) : ∑ p ∈ wp M₀ M₁ N Y, (lq N p : ℚ) ≤ (wp M₀ M₁ N Y).card *
    ((wp M₀ M₁ N Y).card + 8 + 2 * (sg' C M₀ M₁ N Y).card + 4 * L) := by
  set W := wp M₀ M₁ N Y with hW
  set A := W.filter fun p => p ∈ M₀ with hA
  set B := W.filter fun p => ¬ p ∈ M₀ with hB
  have hJ := (jl_le H N Y).1
  have hc : A.card + B.card = W.card := card_filter_add_card_filter_not _
  have c0 : (M₀.filter fun q => q ∈ pts N Y).card ≤ A.card + L := by
    refine (card_le_card (t := A ∪ jp M₀ M₁ N Y) fun q hq => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left hJ _))
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    by_cases h3 : q ∈ M₀ ∩ M₁
    · exact mem_union_right _ (mem_filter.2 ⟨h2, h3⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨h2, mem_union_left _ h1, h3⟩, h1⟩)
  have c1 : (M₁.filter fun q => q ∈ pts N Y).card ≤ B.card + L := by
    refine (card_le_card (t := B ∪ jp M₀ M₁ N Y) fun q hq => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left hJ _))
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    by_cases h3 : q ∈ M₀ ∩ M₁
    · exact mem_union_right _ (mem_filter.2 ⟨h2, h3⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨h2, mem_union_right _ h1, h3⟩,
        fun h => h3 (mem_inter.2 ⟨h, h1⟩)⟩)
  have s0 : ∑ p ∈ A, lq N p ≤ A.card * (8 + 2 * (sg' C M₀ M₁ N Y).card + 4 * L + 2 * B.card) := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    have := (lq_W H N ((mem_pts N).1 (mem_filter.1 h1).1)).1 h2
    omega
  have s1 : ∑ p ∈ B, lq N p ≤ B.card * (8 + 2 * (sg' C M₀ M₁ N Y).card + 4 * L + 2 * A.card) := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4, -⟩ := mem_filter.1 h1
    have := (lq_W H N ((mem_pts N).1 h3)).2 ((mem_union.1 h4).resolve_left h2)
    omega
  have e : ∑ p ∈ W, (lq N p : ℚ) = (∑ p ∈ A, lq N p : ℕ) + (∑ p ∈ B, lq N p : ℕ) := by
    push_cast; rw [← sum_filter_add_sum_filter_not W fun p => p ∈ M₀]
  have s0' := (Nat.cast_le (α := ℚ)).2 s0
  have s1' := (Nat.cast_le (α := ℚ)).2 s1
  have hc' : (W.card : ℚ) = A.card + B.card := by exact_mod_cast hc.symm
  rw [e, hc']
  push_cast at s0' s1' ⊢
  nlinarith [sq_nonneg ((A.card : ℚ) - B.card)]

/-- **A part that loses something.** -/
theorem big_part {Y : N.P} (h3 : 3 ≤ sz N Y) (h : 0 < hh m N Y) :
    m ≤ (wp M₀ M₁ N Y).card + 4 * L + 25 := by
  obtain ⟨m0, f0, f1, f2, f3⟩ := facs H
  have h1 := loss H N Y
  have h2 := jl_le' H N Y
  set τ : ℚ := 40 / m
  set σ : ℚ := (((sg' C M₀ M₁ N Y).card : ℕ) : ℚ) with hσ
  have t0 : (0 : ℚ) ≤ 1 / 2 - τ := by linarith
  have h4 : 0 ≤ ∑ p ∈ sg' C M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - τ) * lr N p) :=
    sum_nonneg fun p _ => by have := mul_nonneg t0 (Nat.cast_nonneg (α := ℚ) (lr N p)); positivity
  have h5 : 0 ≤ ∑ p ∈ wp M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - τ) * lr N p) :=
    sum_nonneg fun p _ => by have := mul_nonneg t0 (Nat.cast_nonneg (α := ℚ) (lr N p)); positivity
  have h6 : (0 : ℚ) ≤ lam C N Y * ((M₀.card + M₁.card : ℚ) / 4) := by positivity
  have σ5 : (sg' C M₀ M₁ N Y).card ≤ 5 := by
    by_contra hc
    have : (6 : ℚ) ≤ σ := by rw [hσ]; exact_mod_cast (by omega : 6 ≤ (sg' C M₀ M₁ N Y).card)
    nlinarith
  have σ5' : σ ≤ 5 := by rw [hσ]; exact_mod_cast σ5
  have σ0 : (0 : ℚ) ≤ σ := by positivity
  by_contra hc
  have x6 : 6 ≤ (wp M₀ M₁ N Y).card := by
    by_contra h7
    have := sz_le H N Y
    exact absurd (few H N h3 (by omega)) (not_le.2 h)
  have h7 : (9 / 20 : ℚ) * ∑ p ∈ wp M₀ M₁ N Y, ((m : ℚ) - lq N p) ≤
      ∑ p ∈ wp M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - τ) * lr N p) := by
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    have h5 : (lq N p + lr N p + un tr bag p : ℚ) = m := by exact_mod_cast deg_split H N p
    have h6 : (0 : ℚ) ≤ un tr bag p := by positivity
    have h8 : (9 / 20 : ℚ) * lr N p ≤ (1 / 2 - τ) * lr N p :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h8 := lq_sum H N Y
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h7
  rw [← hσ] at h8
  have x6' : (6 : ℚ) ≤ (wp M₀ M₁ N Y).card := by exact_mod_cast x6
  have x7 : ((wp M₀ M₁ N Y).card : ℚ) + 4 * L + 26 ≤ m := by
    exact_mod_cast (by omega : (wp M₀ M₁ N Y).card + 4 * L + 26 ≤ m)
  generalize ((wp M₀ M₁ N Y).card : ℚ) = x at *
  have h9 : 0 ≤ (x - 6) * (m - 4 * L - 26 - x) := mul_nonneg (by linarith) (by linarith)
  have h10 : x * (x + 8 + 2 * σ + 4 * L) ≤ x * (x + 18 + 4 * L) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h11 : 0 ≤ (m : ℚ) * σ := by positivity
  nlinarith

/-- The size of the loss. -/
theorem big_le (Y : N.P) : hh m N Y ≤ 9 / 4 * m - (wp M₀ M₁ N Y).card := by
  obtain ⟨m0, f0, f1, f2, f3⟩ := facs H
  have h1 := loss H N Y
  have h2 := jl_le' H N Y
  set τ : ℚ := 40 / m
  set σ : ℚ := (((sg' C M₀ M₁ N Y).card : ℕ) : ℚ) with hσ
  have t0 : (0 : ℚ) ≤ 1 / 2 - τ := by linarith
  have h4 : 0 ≤ ∑ p ∈ sg' C M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - τ) * lr N p) :=
    sum_nonneg fun p _ => by have := mul_nonneg t0 (Nat.cast_nonneg (α := ℚ) (lr N p)); positivity
  have h5 : ((wp M₀ M₁ N Y).card : ℚ) ≤
      ∑ p ∈ wp M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - τ) * lr N p) := by
    rw [← mul_one ((wp M₀ M₁ N Y).card : ℚ), ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨-, k1, k2⟩ := mem_filter.1 hp
    have k3 : (2 : ℚ) ≤ un tr bag p := by
      have := H.mt p k1 k2
      rw [un_eq p H.card3]; exact_mod_cast this.trans (Nat.le_add_right _ _)
    have := mul_nonneg t0 (Nat.cast_nonneg (α := ℚ) (lr N p))
    linarith
  have h6 : (0 : ℚ) ≤ lam C N Y * ((M₀.card + M₁.card : ℚ) / 4) := by positivity
  have σ0 : (0 : ℚ) ≤ m * σ := by positivity
  linarith

end

end ReflMap
