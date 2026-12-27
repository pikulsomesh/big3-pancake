import Dense.ExactPick
import Dense.ExactTrace
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-! Almost exact sets are near exact ones, for a
group acting on a system of triples, transitively on the lines. -/

namespace Dense

set_option linter.unusedSectionVars false

open Finset
open scoped Pointwise

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

/-- the lines without exactly one point in `Z` -/
def bad (pts : L → Finset P) (Z : Finset P) : Finset L :=
  univ.filter fun l => ((pts l).filter fun p => p ∈ Z).card ≠ 1

namespace Lines
variable {pts : L → Finset P} {m : ℕ} (A : Lines pts m)

lemma mem_bad {Z : Finset P} {l : L} :
    l ∈ bad pts Z ↔ ((pts l).filter fun p => p ∈ Z).card ≠ 1 := by simp [bad]

include A

/-- incidences with a set of lines -/
lemma inc (s : Finset P) (B : Finset L) :
    ∑ p ∈ s, (B.filter fun l => p ∈ pts l).card ≤ 3 * B.card := by
  simp only [card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun l _ => ?_
  rw [← card_filter, ← A.three l]
  exact card_le_card fun p hp => (mem_filter.1 hp).2

/-- **Gap**, as an inequality. -/
lemma gap {Z Z' : Finset P} (h : Z.card = Z'.card) :
    m * (Z \ Z').card ≤ (Z \ Z').card * (Z \ Z').card + 3 * ((bad pts Z).card + (bad pts Z').card) := by
  have h1 : (Z' \ Z).card = (Z \ Z').card := card_sdiff_comm h.symm
  set B := bad pts Z ∪ bad pts Z'
  have key : ∀ p ∈ Z \ Z', m ≤ (B.filter fun l => p ∈ pts l).card + (Z' \ Z).card := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_sdiff.1 hp
    rw [← A.deg p, ← card_filter_add_card_filter_not (s := univ.filter fun l => p ∈ pts l)
      (fun l => l ∈ B)]
    refine Nat.add_le_add (card_le_card fun l hl => ?_) ?_
    · simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact hl.symm
    have hq : ∀ l ∈ (univ.filter fun l => p ∈ pts l).filter (fun l => l ∉ B),
        ∃ q, q ∈ pts l ∧ q ∈ Z' \ Z := by
      intro l hl
      simp only [mem_filter, mem_univ, true_and, B, mem_union, mem_bad, not_or, not_not] at hl
      obtain ⟨hpl, hZ, hZ'⟩ := hl
      obtain ⟨q, hq⟩ := card_eq_one.1 hZ'
      have hq' : q ∈ (pts l).filter fun p => p ∈ Z' := by rw [hq]; exact mem_singleton_self q
      obtain ⟨h3, h4⟩ := mem_filter.1 hq'
      refine ⟨q, h3, mem_sdiff.2 ⟨h4, fun h5 => hp2 ?_⟩⟩
      have := card_le_one.1 hZ.le p (mem_filter.2 ⟨hpl, hp1⟩) q (mem_filter.2 ⟨h3, h5⟩)
      rwa [this]
    have : Nonempty P := ⟨p⟩
    choose! f hf1 hf2 using hq
    refine card_le_card_of_injOn f (fun l hl => hf2 l hl) fun l hl l' hl' he => ?_
    have h6 : p ≠ f l := fun h => (mem_sdiff.1 (hf2 l hl)).2 (h ▸ hp1)
    exact A.two h6 (mem_filter.1 (mem_filter.1 hl).1).2 (hf1 l hl)
      (mem_filter.1 (mem_filter.1 hl').1).2 (he ▸ hf1 l' hl')
  have h2 := sum_le_sum key
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, h1] at h2
  have h3 := A.inc (Z \ Z') B
  have h4 : B.card ≤ (bad pts Z).card + (bad pts Z').card := card_union_le _ _
  rw [mul_comm]
  omega

/-- **Gap**. -/
lemma gap' {Z Z' : Finset P} (h : Z.card = Z'.card) (hZ : 10 ^ 23 * (bad pts Z).card ≤ m * m)
    (hZ' : 10 ^ 23 * (bad pts Z').card ≤ m * m) :
    10 ^ 24 * (Z \ Z').card ≤ 61 * m ∨ (10 ^ 24 - 61) * m ≤ 10 ^ 24 * (Z \ Z').card := by
  by_contra! hc
  have h1 := A.gap h
  generalize (Z \ Z').card = d at *
  obtain ⟨h2, h3⟩ := hc
  norm_num at h2 h3 hZ hZ'
  zify at *
  nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3)]

/-- the indicator function -/
def ind (X : Finset P) (p : P) : ℚ := if p ∈ X then 1 else 0

omit A in
lemma sum_ind (X s : Finset P) : ∑ p ∈ s, ind X p = (s.filter fun p => p ∈ X).card := by
  simp [ind, card_filter]

omit A in
lemma sum_ind_mul (X Y : Finset P) : ∑ p, ind X p * ind Y p = (X ∩ Y).card := by
  rw [show X ∩ Y = univ.filter fun p => p ∈ X ∩ Y by ext; simp, card_filter]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  by_cases h1 : p ∈ X <;> by_cases h2 : p ∈ Y <;> simp [ind, h1, h2]

lemma sum_line (X Y : Finset P) :
    ∑ l, (∑ p ∈ pts l, (ind X p - ind Y p)) ^ 2 ≤ 9 * ((bad pts X).card + (bad pts Y).card) := by
  have h : ∀ l, (∑ p ∈ pts l, (ind X p - ind Y p)) ^ 2 ≤
      9 * ((if l ∈ bad pts X then 1 else 0) + if l ∈ bad pts Y then 1 else 0) := by
    intro l
    rw [sum_sub_distrib, sum_ind, sum_ind]
    have h1 : (((pts l).filter fun p => p ∈ X).card : ℚ) ≤ 3 := by
      exact_mod_cast (card_filter_le _ _).trans (A.three l).le
    have h2 : (((pts l).filter fun p => p ∈ Y).card : ℚ) ≤ 3 := by
      exact_mod_cast (card_filter_le _ _).trans (A.three l).le
    have h3 : (0 : ℚ) ≤ ((pts l).filter fun p => p ∈ X).card := by positivity
    have h4 : (0 : ℚ) ≤ ((pts l).filter fun p => p ∈ Y).card := by positivity
    by_cases hX : l ∈ bad pts X
    · rw [ite_eq_left hX]
      split_ifs <;> nlinarith
    by_cases hY : l ∈ bad pts Y
    · rw [ite_eq_left hY]
      split_ifs <;> nlinarith
    rw [ite_eq_right hX, ite_eq_right hY]
    rw [mem_bad, not_not] at hX hY
    rw [hX, hY]; norm_num
  refine (sum_le_sum fun l _ => h l).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib]
  simp

/-- **Few translates**: sets which are pairwise far apart. -/
theorem few (T : Finset (Finset P)) {n : ℕ} (hm : 0 < m) (hn : 100 * n ≤ 301 * m)
    (hv : 100 * Fintype.card P ≤ 901 * m) (hc : ∀ X ∈ T, X.card = n)
    (hb : ∀ X ∈ T, 10 ^ 23 * (bad pts X).card ≤ m * m)
    (hf : ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → (10 ^ 24 - 61) * m ≤ 10 ^ 24 * (X \ Y).card) :
    T.card < cnt 15 := by
  by_contra! hT
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hn' : (100 * n : ℚ) ≤ 301 * m := by exact_mod_cast hn
  have hv' : (100 * Fintype.card P : ℚ) ≤ 901 * m := by exact_mod_cast hv
  have hb' : ∀ X ∈ T, (10 ^ 23 * (bad pts X).card : ℚ) ≤ m * m := fun X hX => by
    exact_mod_cast hb X hX
  have hf' : ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → ((10 ^ 24 - 61) * m : ℚ) ≤ 10 ^ 24 * (X \ Y).card :=
    fun X hX Y hY h => by
      have := hf X hX Y hY h
      norm_num at this ⊢
      exact_mod_cast this
  have hi : ∀ X ∈ T, ∀ Y, ((X \ Y).card + (X ∩ Y).card : ℚ) = n := fun X hX Y => by
    rw [← hc X hX]; exact_mod_cast card_sdiff_add_card_inter X Y
  obtain ⟨a, b, h1, h2⟩ := exists_pairs (fun X Y : Finset P => ((X ∩ Y).card : ℚ)) hm' 15 T
    (fun X hX Y hY h => ⟨by positivity, by
      have := hf' X hX Y hY h
      have := hi X hX Y
      norm_num at *; linarith⟩) hT
  set w : Fin 15 → P → ℚ := fun k p => ind (a k) p - ind (b k) p with hw
  set d : Fin 15 → ℚ := fun k => ((a k \ b k).card : ℚ) with hd
  have hww : ∀ k j, ∑ p, w k p * w j p = ((a k ∩ a j).card : ℚ) - (b k ∩ a j).card -
      (a k ∩ b j).card + (b k ∩ b j).card := fun k j => by
    simp only [hw, sub_mul, mul_sub, sum_sub_distrib, sum_ind_mul]; ring
  have hdk : ∀ k, (10 ^ 24 - 61) * (m : ℚ) ≤ 10 ^ 24 * d k := fun k =>
    hf' _ (h1 k).1 _ (h1 k).2.1 (h1 k).2.2
  have hd0 : ∀ k, 0 < d k := fun k => by have := hdk k; norm_num at this; linarith
  have hself : ∀ k, ∑ p, w k p * w k p = 2 * d k := fun k => by
    have e1 := hi _ (h1 k).1 (b k)
    rw [hww, inter_self, inter_self, hc _ (h1 k).1, hc _ (h1 k).2.1, inter_comm (b k)]
    simp only [hd]; linarith
  have hoff : ∀ k j, k ≠ j → |∑ p, w k p * w j p| ≤ m / 8 := by
    have : ∀ k j, k < j → |∑ p, w k p * w j p| ≤ m / 8 := fun k j h => by
      rw [hww]; exact h2 k j h
    intro k j h
    rcases lt_or_gt_of_ne h with h | h
    · exact this k j h
    · simp only [mul_comm (w k _)]; exact this j k h
  set c : Fin 15 → ℚ := fun k => m / (2 * d k) with hcdef
  have hc0 : ∀ k, 0 ≤ c k := fun k => by have := hd0 k; positivity
  have hc1 : ∀ k, c k ≤ 51 / 100 := fun k => by
    have h3 := hd0 k
    have h4 := hdk k
    rw [hcdef, div_le_iff₀ (by positivity)]
    norm_num at h4; linarith
  have hc2 : ∀ k, c k * (2 * d k) = m := fun k => div_mul_cancel₀ _ (by have := hd0 k; positivity)
  have ht := A.trace w c (fun k => by
      simp only [hw, sum_sub_distrib, sum_ind, filter_mem_eq_inter, univ_inter]
      rw [hc _ (h1 k).1, hc _ (h1 k).2.1, sub_self]) (by
      obtain ⟨p, -⟩ : (a 0 \ b 0).Nonempty := card_pos.1 (by have := hd0 0; simp only [hd] at this; exact_mod_cast this)
      exact Fintype.card_pos_iff.2 ⟨p⟩)
  have t1 : ∑ k, c k * (∑ l, (∑ p ∈ pts l, w k p) ^ 2 - m * ∑ p, w k p ^ 2) ≤
      ∑ _k : Fin 15, (-(999 / 1000) * (m : ℚ) ^ 2) := by
    refine sum_le_sum fun k _ => ?_
    have h3 := A.sum_line (a k) (b k)
    have h4 := hb' _ (h1 k).1
    have h5 := hb' _ (h1 k).2.1
    have h6 : ∑ p, w k p ^ 2 = 2 * d k := by rw [← hself]; simp only [pow_two]
    have h7 : ∑ l, (∑ p ∈ pts l, w k p) ^ 2 ≤ 1 / 1000 * (m : ℚ) ^ 2 := by
      refine h3.trans ?_
      norm_num at h4 h5
      nlinarith
    rw [h6, mul_sub, show c k * (m * (2 * d k)) = m * (c k * (2 * d k)) by ring, hc2]
    have h8 : c k * ∑ l, (∑ p ∈ pts l, w k p) ^ 2 ≤ 51 / 100 * (1 / 1000 * (m : ℚ) ^ 2) :=
      mul_le_mul (hc1 k) h7 (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    nlinarith
  have t2 : ∑ k, ∑ j, c k * c j * (∑ p, w k p * w j p) ^ 2 ≤
      ∑ k : Fin 15, ∑ j : Fin 15, (m : ℚ) ^ 2 * (41 / 10000 + if k = j then 1 else 0) := by
    refine sum_le_sum fun k _ => sum_le_sum fun j _ => ?_
    by_cases h : k = j
    · subst h
      rw [hself, ite_eq_left rfl, show c k * c k * (2 * d k) ^ 2 = (c k * (2 * d k)) ^ 2 by ring, hc2]
      nlinarith
    · rw [ite_eq_right h]
      have h3 : (∑ p, w k p * w j p) ^ 2 ≤ (m / 8 : ℚ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hoff k j h) 2
      have h4 : c k * c j ≤ 51 / 100 * (51 / 100) :=
        mul_le_mul (hc1 k) (hc1 j) (hc0 j) (by norm_num)
      refine (mul_le_mul h4 h3 (sq_nonneg _) (by norm_num)).trans ?_
      nlinarith
  have t3 : ∑ k : Fin 15, ∑ j : Fin 15, (m : ℚ) ^ 2 * (41 / 10000 + if k = j then 1 else 0) =
      (m : ℚ) ^ 2 * (159225 / 10000) := by
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_eq,
      mem_univ, ite_true]
    norm_num
  rw [t3] at t2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at t1
  push_cast at t1
  nlinarith

/-! ### The group -/

variable {G : Type*} [Group G] [Fintype G] [MulAction G P] [MulAction G L]
  (hG : ∀ (g : G) (l : L) (p : P), g • p ∈ pts (g • l) ↔ p ∈ pts l)

omit A in
include hG in
lemma card_smul_line (g : G) (l : L) {Z Z' : Finset P} (h : ∀ p, g • p ∈ Z' ↔ p ∈ Z) :
    ((pts (g • l)).filter fun p => p ∈ Z').card = ((pts l).filter fun p => p ∈ Z).card := by
  symm
  refine card_bij (fun p _ => g • p) (fun p hp => ?_) (fun p _ q _ h => MulAction.injective g h)
    fun p hp => ⟨g⁻¹ • p, ?_, smul_inv_smul g p⟩
  · rw [mem_filter] at hp ⊢; rwa [hG, h]
  · rw [mem_filter] at hp ⊢; rwa [← hG g, ← h, smul_inv_smul]

omit A in
include hG in
lemma bad_smul (g : G) (Z : Finset P) : (bad pts (g • Z)).card = (bad pts Z).card := by
  symm
  have key : ∀ l, g • l ∈ bad pts (g • Z) ↔ l ∈ bad pts Z := fun l => by
    rw [mem_bad, mem_bad, card_smul_line hG g l fun p => smul_mem_smul_finset_iff g]
  exact card_bij (fun l _ => g • l) (fun l hl => (key l).2 hl)
    (fun p _ q _ h => MulAction.injective g h)
    fun l hl => ⟨g⁻¹ • l, by rwa [← key, smul_inv_smul], smul_inv_smul g l⟩

omit A in
/-- An invariant nonempty set of lines is a large part of all lines. -/
lemma orbit_large [MulAction.IsPretransitive G L] (H : Subgroup G) (B : Finset L)
    (hB : ∀ h ∈ H, ∀ l ∈ B, h • l ∈ B) {l : L} (hl : l ∈ B) :
    Fintype.card L ≤ H.index * B.card := by
  classical
  have h1 : Nat.card (MulAction.orbit G l) * Nat.card (MulAction.stabilizer G l) = Nat.card G := by
    simpa [Nat.card_eq_fintype_card] using MulAction.card_orbit_mul_card_stabilizer_eq_card_group G l
  have h2 : Nat.card (MulAction.orbit H l) * Nat.card (MulAction.stabilizer H l) = Nat.card H := by
    simpa [Nat.card_eq_fintype_card] using MulAction.card_orbit_mul_card_stabilizer_eq_card_group H l
  have h3 : Nat.card (MulAction.orbit G l) = Fintype.card L := by
    rw [MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
  have h4 : Nat.card (MulAction.orbit H l) ≤ B.card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Finset.finite_toSet B)
    rintro _ ⟨h, rfl⟩
    exact hB h h.2 l hl
  have h5 : Nat.card (MulAction.stabilizer H l) ≤ Nat.card (MulAction.stabilizer G l) :=
    Nat.card_le_card_of_injective
      (fun x => (⟨x.1.1, x.2⟩ : MulAction.stabilizer G l)) fun x y h => by
        apply Subtype.ext; apply Subtype.ext; exact congrArg (fun z => z.1) h
  have h6 := H.card_mul_index
  have h7 : 0 < Nat.card (MulAction.stabilizer G l) := Nat.card_pos
  rw [h3] at h1
  refine Nat.le_of_mul_le_mul_right ?_ h7
  calc _ = _ := h1
    _ = Nat.card (MulAction.orbit H l) * Nat.card (MulAction.stabilizer H l) * H.index := by
      rw [h2, h6]
    _ ≤ B.card * Nat.card (MulAction.stabilizer G l) * H.index := by gcongr
    _ = _ := by ring

include hG

/-- **Exact set**. -/
theorem exact_set [MulAction.IsPretransitive G L] (Z : Finset P)
    (hZ : 10 ^ 23 * (bad pts Z).card ≤ m * m) (hn : 100 * Z.card ≤ 301 * m)
    (hv0 : 590 * m ≤ 100 * Fintype.card P) (hv : 100 * Fintype.card P ≤ 901 * m) :
    ∃ Z' : Finset P, bad pts Z' = ∅ ∧ 10 ^ 23 * (symmDiff Z' Z).card ≤ 25 * m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Z, card_eq_zero.1 (by omega), by simp⟩
  have hbg : ∀ g : G, 10 ^ 23 * (bad pts (g • Z)).card ≤ m * m := fun g => by
    rwa [bad_smul hG]
  have hmv : ∀ g h : G, (g • Z \ h • Z).card = ((h⁻¹ * g) • Z \ Z).card := fun g h => by
    rw [← card_smul_finset h ((h⁻¹ * g) • Z \ Z), smul_finset_sdiff, smul_smul, mul_inv_cancel_left]
  have hgap : ∀ g : G, 10 ^ 24 * (g • Z \ Z).card ≤ 61 * m ∨
      (10 ^ 24 - 61) * m ≤ 10 ^ 24 * (g • Z \ Z).card := fun g =>
    A.gap' (card_smul_finset g Z) (hbg g) hZ
  let H : Subgroup G :=
    { carrier := {g | 10 ^ 24 * (g • Z \ Z).card ≤ 61 * m}
      one_mem' := by simp
      mul_mem' := fun {g h} hg hh => by
        simp only [Set.mem_setOf_eq] at hg hh ⊢
        have h1 : ((g * h) • Z \ Z).card ≤ ((g * h) • Z \ g • Z).card + (g • Z \ Z).card :=
          (card_le_card (sdiff_triangle _ _ _)).trans (card_union_le _ _)
        rw [hmv, inv_mul_cancel_left] at h1
        rcases hgap (g * h) with h2 | h2
        · exact h2
        · norm_num at *; omega
      inv_mem' := fun {g} hg => by
        simp only [Set.mem_setOf_eq] at hg ⊢
        have h1 := hmv 1 g
        rw [one_smul, mul_one] at h1
        rwa [← h1, card_sdiff_comm (card_smul_finset g Z).symm] }
  have hH : ∀ g, g ∈ H ↔ 10 ^ 24 * (g • Z \ Z).card ≤ 61 * m := fun g => Iff.rfl
  -- the index
  have hidx : H.index < cnt 15 := by
    let f : G ⧸ H → Finset P := fun q => q.out • Z
    have hfar : ∀ q q' : G ⧸ H, q ≠ q' → (10 ^ 24 - 61) * m ≤ 10 ^ 24 * (f q \ f q').card := by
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
    have h1 := A.few (univ.image f) hm hn hv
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
  have hd : 10 ^ 24 * (symmDiff Z' Z).card ≤ 244 * m := by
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
    have h4 : ∀ h : H, 10 ^ 24 * (univ.filter fun p => ¬(h • p ∈ Z ↔ p ∈ Z)).card ≤ 122 * m := by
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
    calc Fintype.card H * (10 ^ 24 * (symmDiff Z' Z).card)
        = 10 ^ 24 * ((symmDiff Z' Z).card * Fintype.card H) := by ring
      _ ≤ 10 ^ 24 * (2 * ∑ h : H, (univ.filter fun p => ¬(h • p ∈ Z ↔ p ∈ Z)).card) :=
          Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h3))
      _ = 2 * (10 ^ 24 * ∑ h : H, (univ.filter fun p => ¬(h • p ∈ Z ↔ p ∈ Z)).card) := by ring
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
  have h4 : 10 ^ 24 * (bad pts Z').card ≤ 254 * (m * m) := by
    have := Nat.mul_le_mul_right m hd
    nlinarith
  rw [cnt_15] at hidx
  have h5 : Fintype.card L ≤ 5684598700113554176062 * (bad pts Z').card :=
    h1.trans (Nat.mul_le_mul_right _ hidx.le)
  have h6 : 590 * (m * m) ≤ 300 * Fintype.card L := by nlinarith
  have h7 : 0 < m * m := Nat.mul_pos hm hm
  omega

end Lines
end Dense
