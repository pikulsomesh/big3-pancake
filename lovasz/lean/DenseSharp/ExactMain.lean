import DenseSharp.ExactFew
import DenseSharp.TreeIface
import Dense.ExactGroup

/-! **Almost exact sets are near exact ones**, with `β = 1/50000`: if all but `m² / 50000` lines
have exactly one point in `Z`, then some `Z'` with at most `m / 2000` points outside `Z` has exactly one
point on every line. -/

namespace DenseSharp

set_option linter.unusedSectionVars false

open Finset Dense Dense.Lines
open scoped Pointwise

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

section
variable {pts : L → Finset P} {m : ℕ} (A : Dense.Lines pts m)

include A

/-- **Gap**. -/
lemma gap_sharp {Z Z' : Finset P} (h : Z.card = Z'.card) (hZ : 50000 * (bad pts Z).card ≤ m * m)
    (hZ' : 50000 * (bad pts Z').card ≤ m * m) :
    500000 * (Z \ Z').card ≤ 61 * m ∨ (500000 - 61) * m ≤ 500000 * (Z \ Z').card := by
  by_contra! hc
  have h1 := A.gap h
  generalize (Z \ Z').card = d at *
  obtain ⟨h2, h3⟩ := hc
  norm_num at h2 h3 hZ hZ'
  zify at *
  nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3)]


variable {G : Type*} [Group G] [Fintype G] [MulAction G P] [MulAction G L]
  (hG : ∀ (g : G) (l : L) (p : P), g • p ∈ pts (g • l) ↔ p ∈ pts l)

include hG

theorem exact_sharp [MulAction.IsPretransitive G L] (Z : Finset P)
    (hZ : 50000 * (bad pts Z).card ≤ m * m) (hn : 10000 * Z.card ≤ 30001 * m)
    (hv0 : 5998 * m ≤ 1000 * Fintype.card P) (hv : 10000 * Fintype.card P ≤ 90003 * m) :
    ∃ Z' : Finset P, bad pts Z' = ∅ ∧ 500000 * (symmDiff Z' Z).card ≤ 244 * m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Z, card_eq_zero.1 (by omega), by simp⟩
  have hbg : ∀ g : G, 50000 * (bad pts (g • Z)).card ≤ m * m := fun g => by
    rwa [bad_smul hG]
  have hmv : ∀ g h : G, (g • Z \ h • Z).card = ((h⁻¹ * g) • Z \ Z).card := fun g h => by
    rw [← card_smul_finset h ((h⁻¹ * g) • Z \ Z), smul_finset_sdiff, smul_smul, mul_inv_cancel_left]
  have hgap : ∀ g : G, 500000 * (g • Z \ Z).card ≤ 61 * m ∨
      (500000 - 61) * m ≤ 500000 * (g • Z \ Z).card := fun g =>
    gap_sharp A (card_smul_finset g Z) (hbg g) hZ
  let H : Subgroup G :=
    { carrier := {g | 500000 * (g • Z \ Z).card ≤ 61 * m}
      one_mem' := by simp
      mul_mem' := fun {g h} hg hh => by
        simp only [Set.mem_ofPred_eq] at hg hh ⊢
        have h1 : ((g * h) • Z \ Z).card ≤ ((g * h) • Z \ g • Z).card + (g • Z \ Z).card :=
          (card_le_card (sdiff_triangle _ _ _)).trans (card_union_le _ _)
        rw [hmv, inv_mul_cancel_left] at h1
        rcases hgap (g * h) with h2 | h2
        · exact h2
        · norm_num at *; omega
      inv_mem' := fun {g} hg => by
        simp only [Set.mem_ofPred_eq] at hg ⊢
        have h1 := hmv 1 g
        rw [one_smul, mul_one] at h1
        rwa [← h1, card_sdiff_comm (card_smul_finset g Z).symm] }
  have hH : ∀ g, g ∈ H ↔ 500000 * (g • Z \ Z).card ≤ 61 * m := fun g => Iff.rfl
  -- the index
  have hidx : H.index ≤ 3649 := by
    let f : G ⧸ H → Finset P := fun q => q.out • Z
    have hfar : ∀ q q' : G ⧸ H, q ≠ q' → (500000 - 61) * m ≤ 500000 * (f q \ f q').card := by
      intro q q' h
      simp only [f]
      rw [hmv]
      refine (hgap _).resolve_left fun h1 => h ?_
      rw [← q.out_eq', ← q'.out_eq']
      exact (QuotientGroup.eq.2 ((hH _).2 h1)).symm
    have hinj : Function.Injective f := fun q q' h => by
      by_contra h1
      have := hfar q q' h1
      rw [h, sdiff_self] at this
      norm_num at this; omega
    have h1 := few_sharp A (univ.image f) hm hn hv0 hv
      (fun X hX => by obtain ⟨q, -, rfl⟩ := mem_image.1 hX; exact card_smul_finset _ _)
      (fun X hX => by obtain ⟨q, -, rfl⟩ := mem_image.1 hX; exact hbg _)
      (fun X hX Y hY h => by
        obtain ⟨q, -, rfl⟩ := mem_image.1 hX
        obtain ⟨q', -, rfl⟩ := mem_image.1 hY
        exact hfar q q' fun e => h (by rw [e]))
    rwa [card_image_of_injective _ hinj, card_univ, ← Nat.card_eq_fintype_card] at h1
  -- the majority
  let F : P → ℕ := fun p => (univ.filter fun h : H => h • p ∈ Z).card
  let Z' : Finset P := univ.filter fun p => Fintype.card H < 2 * F p
  have hF : ∀ (h : H) (p : P), F (h • p) = F p := fun h p =>
    card_bij (fun x _ => x * h) (fun x hx => by simpa [mul_smul] using hx)
      (fun x _ y _ e => mul_right_cancel e)
      fun x hx => ⟨x * h⁻¹, by simpa [mul_smul] using hx, by simp⟩
  have hZ' : ∀ (h : H) (p : P), h • p ∈ Z' ↔ p ∈ Z' := fun h p => by simp [Z', hF]
  have hN : 0 < Fintype.card H := Fintype.card_pos
  have hd : 500000 * (symmDiff Z' Z).card ≤ 244 * m := by
    have h1 : ∀ p ∈ symmDiff Z' Z,
        Fintype.card H ≤ 2 * (univ.filter fun h : H => ¬(h • p ∈ Z ↔ p ∈ Z)).card := by
      intro p hp
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset H)) (fun h => h • p ∈ Z)
      rw [card_univ] at h2
      have h3 : F p = (univ.filter fun h : H => h • p ∈ Z).card := rfl
      rcases mem_symmDiff.1 hp with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · have h6 := (mem_filter.1 h4).2
        simp only [h5, iff_false, not_not]; omega
      · have h6 : ¬ Fintype.card H < 2 * F p := fun h => h5 (mem_filter.2 ⟨mem_univ _, h⟩)
        simp only [h4, iff_true]; omega
    have h2 := sum_le_sum h1
    rw [sum_const, smul_eq_mul, ← mul_sum] at h2
    have h3 : ∑ p ∈ symmDiff Z' Z, (univ.filter fun h : H => ¬(h • p ∈ Z ↔ p ∈ Z)).card ≤
        ∑ h : H, (univ.filter fun p => ¬(h • p ∈ Z ↔ p ∈ Z)).card := by
      refine (sum_le_sum_of_subset (subset_univ _)).trans (le_of_eq ?_)
      simp only [card_filter]; exact sum_comm
    have h4 : ∀ h : H, 500000 * (univ.filter fun p => ¬(h • p ∈ Z ↔ p ∈ Z)).card ≤ 122 * m := by
      intro h
      have h5 : (univ.filter fun p => ¬(h • p ∈ Z ↔ p ∈ Z)) ⊆
          ((h : G)⁻¹ • Z \ Z) ∪ (Z \ (h : G)⁻¹ • Z) := by
        intro p hp
        have h6 := (mem_filter.1 hp).2
        rw [mem_union, mem_sdiff, mem_sdiff, mem_inv_smul_finset_iff]
        change ¬ ((h : G) • p ∈ Z ↔ p ∈ Z) at h6
        tauto
      have h7 := (card_le_card h5).trans (card_union_le _ _)
      rw [card_sdiff_comm (card_smul_finset _ Z).symm] at h7
      have h8 := (hH _).1 (H.inv_mem h.2)
      omega
    have h5 := sum_le_sum fun h (_ : h ∈ (univ : Finset H)) => h4 h
    rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at h5
    refine Nat.le_of_mul_le_mul_left ?_ hN
    calc Fintype.card H * (500000 * (symmDiff Z' Z).card)
        = 500000 * ((symmDiff Z' Z).card * Fintype.card H) := by ring
      _ ≤ 500000 * (2 * ∑ h : H, (univ.filter fun p => ¬(h • p ∈ Z ↔ p ∈ Z)).card) :=
          Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h3))
      _ = 2 * (500000 * ∑ h : H, (univ.filter fun p => ¬(h • p ∈ Z ↔ p ∈ Z)).card) := by ring
      _ ≤ 2 * (Fintype.card H * (122 * m)) := Nat.mul_le_mul_left _ h5
      _ = _ := by ring
  refine ⟨Z', ?_, by omega⟩
  -- no bad line
  by_contra hne
  obtain ⟨l, hl⟩ := nonempty_iff_ne_empty.2 hne
  have h1 := orbit_large H (bad pts Z') (fun h hh l hl => by
    rw [mem_bad] at hl ⊢
    rwa [card_smul_line hG h l fun p => hZ' ⟨h, hh⟩ p]) hl
  have h2 : (bad pts Z').card ≤ (bad pts Z).card + (symmDiff Z' Z).card * m := by
    have h3 : bad pts Z' ⊆ bad pts Z ∪
        (symmDiff Z' Z).biUnion fun p => univ.filter fun l => p ∈ pts l := by
      intro l hl
      rw [mem_union, or_iff_not_imp_right]
      intro h4
      rw [mem_bad] at hl ⊢
      rwa [show ((pts l).filter fun p => p ∈ Z) = (pts l).filter fun p => p ∈ Z' from ?_]
      refine filter_congr fun p hp => ?_
      by_contra h5
      refine h4 (mem_biUnion.2 ⟨p, ?_, mem_filter.2 ⟨mem_univ _, hp⟩⟩)
      rw [mem_symmDiff]; tauto
    refine (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact card_biUnion_le_card_mul _ _ _ fun p _ => (A.deg p).le
  have h3 := A.count
  have h4 : 500000 * (bad pts Z').card ≤ 254 * (m * m) := by
    have := Nat.mul_le_mul_right m hd
    nlinarith
  have h5 : Fintype.card L ≤ 3649 * (bad pts Z').card :=
    h1.trans (Nat.mul_le_mul_right _ hidx)
  have h6 : 5998 * (m * m) ≤ 3000 * Fintype.card L := by nlinarith
  have h7 : 0 < m * m := Nat.mul_pos hm hm
  omega


end

open ManyNeighbours HardCase OddOrders ShortChains Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- **Almost exact sets are near exact ones**, for the points and hexagons of the group. -/
theorem exactSharp {G : Type*} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
    (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
    (_hm : 10 ^ 13 ≤ orderOf (c * b)) :
    ExactSharp a b D (orderOf (c * b)) := by
  intro Z h1 h2 h3 h4
  obtain ⟨Z', h5, h6⟩ := exact_sharp (lines H xb xc T) smul_trh Z (by unfold bad; unfold badL at h1; convert h1) h2 h3 h4
  have h7 : (Z' \ Z).card ≤ (symmDiff Z' Z).card :=
    Finset.card_le_card fun p hp => Finset.mem_symmDiff.2 (Or.inl (Finset.mem_sdiff.1 hp))
  refine ⟨Z', ?_, by omega⟩
  unfold bad at h5; unfold badL; convert h5

end DenseSharp
