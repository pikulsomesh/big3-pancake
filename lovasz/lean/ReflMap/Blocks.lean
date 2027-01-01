import ReflMap.Share

/-! Every block is paid by its parts. -/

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

lemma cut_all {A : Finset P} (h1 : m ≤ 16 * A.card) (h2 : m ≤ 16 * Aᶜ.card) :
    15 * (m * m) ≤ 512 * crs tr A := by
  have key : ∀ A : Finset P, m ≤ 16 * A.card → 3 * A.card ≤ m → 15 * (m * m) ≤ 512 * crs tr A := by
    intro A h1 h2
    have h3 := cut_direct H A
    zify at *
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℤ) ≤ 15 * m - 16 * A.card by linarith)]
  by_cases h3 : 3 * A.card ≤ m
  · exact key A h1 h3
  by_cases h4 : 3 * Aᶜ.card ≤ m
  · have := key Aᶜ h2 h4
    have e : crs tr Aᶜ = crs tr A := by
      unfold crs; congr 1; ext t; simp only [mem_filter, mem_compl, not_not]; tauto
    rwa [e] at this
  · have := H.cut A (by omega) (by omega)
    change m * m ≤ 9 * crs tr A at this
    omega

/-- The number of lines that are not usable. -/
lemma nU : (univ.filter fun t => ¬ Us tr bag t).card ≤ 3 * m := by
  set U := univ.filter fun t => ¬ Us tr bag t with hU
  have h1 : 2 * U.card ≤ ∑ p, mates tr bag p := by
    have h2 : ∀ p, mates tr bag p = ∑ t, if p ∈ tr t ∧ ∃ q ∈ tr t, q ≠ p ∧ bag q = bag p then 1 else 0 := by
      intro p; rw [← card_filter, mates, At, filter_filter]
    rw [sum_congr rfl fun p _ => h2 p, sum_comm, hU, card_filter, mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← card_filter]
    by_cases h : Us tr bag t
    swap
    · rw [ite_eq_left h]
      unfold Us at h; push Not at h
      obtain ⟨p, hp, q, hq, e, hne⟩ := h
      rw [mul_one, ← card_pair hne]
      refine card_le_card fun r hr => ?_
      rw [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact mem_filter.2 ⟨mem_univ _, hp, q, hq, hne.symm, e.symm⟩
      · exact mem_filter.2 ⟨mem_univ _, hq, p, hp, hne, e⟩
    · simp [h]
  have h2 : ∀ p, mates tr bag p ≤ (if p ∈ C then 6 else 0) + (if p ∈ M₀ then 2 else 0) +
      (if p ∈ M₁ then 2 else 0) + 2 * ∑ y ∈ M₀ ∩ M₁, if bag y = bag p then 1 else 0 := by
    intro p
    have h3 : mates tr bag p ≤ lnk tr (univ.filter fun q => bag q = bag p) p := by
      refine card_le_card fun t ht => ?_
      obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨h1, q, h2, h3, mem_filter.2 ⟨mem_univ _, h4⟩⟩
    have h4 := H.lnk_le (univ.filter fun q => bag q = bag p) p
    rw [card_erase_of_mem (by simp)] at h4
    by_cases h5 : p ∈ C
    · have := bag_card H (bag p)
      rw [ite_eq_left ((H.bagC p h5 P₀).2 H.h0).symm] at this
      rw [ite_eq_left h5]; omega
    by_cases h6 : p ∈ M₀ ∪ M₁
    · have h7 := H.bagW p h6
      have h8 := card_inter_add_card_sdiff (univ.filter fun q => bag q = bag p) (M₀ ∩ M₁)
      have h9 : ((univ.filter fun q => bag q = bag p) ∩ (M₀ ∩ M₁)).card =
          ∑ y ∈ M₀ ∩ M₁, if bag y = bag p then 1 else 0 := by
        rw [← card_filter]; congr 1; ext q; simp [and_comm]
      have h10 : 2 ≤ (if p ∈ M₀ then 2 else 0) + (if p ∈ M₁ then 2 else 0) := by
        rcases mem_union.1 h6 with h | h <;> simp [h]
      omega
    · rw [mem_union, not_or] at h6
      have : mates tr bag p = 0 := by
        refine card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
        rintro t - ⟨q, -, h3, h4⟩
        exact h3 (H.sg p q h5 h6.1 h6.2 h4)
      omega
  have h3 := sum_le_sum fun p (_ : p ∈ (univ : Finset P)) => h2 p
  simp only [sum_add_distrib] at h3
  have e : ∀ (X : Finset P) (k : ℕ), (∑ p, if p ∈ X then k else 0) = X.card * k := by
    intro X k
    rw [← sum_filter, sum_const, smul_eq_mul]; congr 2; ext; simp
  rw [e, e, e, ← mul_sum, sum_comm] at h3
  have h4 : ∑ y ∈ M₀ ∩ M₁, ∑ p, (if bag y = bag p then 1 else 0) ≤ (M₀ ∩ M₁).card * 4 := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y _ => ?_
    rw [← card_filter]
    have h5 := bag_card H (bag y)
    have h6 : (univ.filter fun p => bag y = bag p) = univ.filter fun p => bag p = bag y := by
      ext; simp [eq_comm]
    rw [h6]; split_ifs at h5 <;> omega
  have := H.cJ
  have := H.C4
  have := H.cM
  have := H.mL
  have := H.m8
  omega

/-- The usable lines that cross. -/
lemma cut_us {B S O : Finset N.P} (hSO : S ∪ O = B) :
    crs tr (univ.filter fun p => pa N p ∈ S) ≤ 3 * m + (cC N B S + ∑ Y ∈ O, cT N B Y) := by
  have h1 := cutZ (τ := ta tr bag) N hSO
  have h2 := nU H
  refine le_trans ?_ (Nat.add_le_add h2 h1)
  rw [crs, ← card_filter_add_card_filter_not fun t => ¬ Us tr bag t]
  refine Nat.add_le_add (card_le_card fun t ht => ?_) ?_
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩
  · refine card_le_card_of_surjOn (Subtype.val) fun t ht => ?_
    simp only [coe_filter, mem_filter, mem_univ, true_and, not_not, Set.mem_ofPred_eq] at ht
    obtain ⟨⟨⟨p, hp, hpS⟩, q, hq, hqS⟩, hu⟩ := ht
    refine ⟨⟨t, hu⟩, ?_, rfl⟩
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨⟨bag p, mem_image_of_mem _ hp, hpS⟩, bag q, mem_image_of_mem _ hq, hqS⟩

/-- Not almost all points are in the single bags of a block. -/
lemma not_all {B S : Finset N.P} (hB : B ∈ N.𝓑) (hSB : S ⊆ B) (hS : ∀ Y ∈ S, sz N Y = 1) :
    m ≤ 16 * (univ.filter fun p => pa N p ∈ S)ᶜ.card := by
  by_contra hc
  set A := univ.filter fun p => pa N p ∈ S with hA
  have hall : ∀ Y : N.P, Y ∈ B := by
    intro Y
    by_cases hY : Y ∈ S
    · exact hSB hY
    obtain ⟨p, hp, hu⟩ := good_pt H N Y
    have hpY := (mem_pts N).1 hp
    have h1 := H.lnk_le Aᶜ p
    have h2 := card_le_card (erase_subset p Aᶜ)
    have h3 : ((At tr p).filter fun t => ¬ Us tr bag t).card +
        ((At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ q ∈ Aᶜ).card < (At tr p).card := by
      rw [H.deg]
      change un tr bag p + lnk tr Aᶜ p < m
      have := H.mL; have := H.m8
      omega
    obtain ⟨t, ht, hn⟩ : ∃ t ∈ At tr p, t ∉ ((At tr p).filter fun t => ¬ Us tr bag t) ∪
        ((At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ q ∈ Aᶜ) :=
      exists_mem_notMem_of_card_lt_card ((card_union_le _ _).trans_lt h3)
    simp only [mem_union, mem_filter, ht, true_and, not_or, not_not] at hn
    obtain ⟨hus, hno⟩ := hn
    push Not at hno
    have hpt := mem_At.1 ht
    have h4 : 1 < ((tr t).erase p).card := by rw [card_erase_of_mem hpt, H.card3]; omega
    obtain ⟨q, hq, q', hq', hne⟩ := one_lt_card.1 h4
    obtain ⟨hq1, hq2⟩ := mem_erase.1 hq
    obtain ⟨hq1', hq2'⟩ := mem_erase.1 hq'
    have hqS : pa N q ∈ S := by have := hno q hq2 hq1; simpa [hA] using this
    have hqS' : pa N q' ∈ S := by have := hno q' hq2' hq1'; simpa [hA] using this
    have h5 : ∀ r ∈ tr t, pa N r ∈ im N (⟨t, hus⟩ : TU tr bag) := fun r hr => by
      rw [im_eq]; exact mem_image_of_mem _ hr
    have h6 : pa N q ≠ pa N q' := fun h =>
      hne (hus q hq2 q' hq2' (sz_one_inj N (hS _ hqS') h))
    have := two_in N hB (h5 q hq2) (h5 q' hq2') h6 (hSB hqS) (hSB hqS')
    exact hpY ▸ this (h5 p hpt)
  have h1 : Fintype.card N.P ≤ B.card := card_le_card fun Y _ => hall Y
  have h2 : Fintype.card N.P ≤ Fintype.card V := Fintype.card_le_of_surjective _ N.surj
  have h3 : wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
    single_le_sum (f := fun B : Finset N.P => wt B.card) (fun _ _ => Nat.zero_le _) hB
  have h4 := N.count
  have h5 : B.card ≤ wt B.card + 2 := by unfold wt; omega
  omega

/-- The block lines at a single bag, if few points are in single bags. -/
lemma T_small {B S O : Finset N.P} (hSO : S ∪ O = B) (hO : O.card ≤ 1 ∨ ∃ Z ∈ O, O.card = 2 ∧ sz N Z = 2)
    {Y : N.P} (hY : sz N Y = 1) :
    cT N B Y ≤ 8 * (univ.filter fun p => pa N p ∈ S).card + 56 * O.card := by
  set A := univ.filter fun p => pa N p ∈ S with hA
  have hpY : (pts N Y).card ≤ 4 := by have := pts_card H N Y; omega
  obtain ⟨K, hK, hK2⟩ : ∃ K : Finset P, K.card ≤ 7 * O.card ∧ ∀ t, In3 N B t → Y ∈ im N t →
      ∃ p ∈ tr t.1, pa N p = Y ∧ ∃ q ∈ tr t.1, q ≠ p ∧ q ∈ A ∪ K := by
    have key : ∀ t : TU tr bag, In3 N B t → Y ∈ im N t → (im N t).erase Y ⊆ O ∨
        ∃ p ∈ tr t.1, pa N p = Y ∧ ∃ q ∈ tr t.1, q ≠ p ∧ q ∈ A := by
      intro t ht hYt
      by_cases h : (im N t).erase Y ⊆ O
      · exact Or.inl h
      right
      obtain ⟨Z, hZ, hZO⟩ := not_subset.1 h
      obtain ⟨hne, hZ⟩ := mem_erase.1 hZ
      have hZB := ht.2 hZ
      rw [im_eq] at hYt hZ
      obtain ⟨p, hp, hpY⟩ := mem_image.1 hYt
      obtain ⟨q, hq, hqZ⟩ := mem_image.1 hZ
      refine ⟨p, hp, hpY, q, hq, fun h => hne (by rw [← hqZ, h, hpY]), mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [hqZ]; rw [← hSO, mem_union] at hZB; exact hZB.resolve_right hZO
    rcases hO with h | ⟨Z, hZ, h2, hz⟩
    · refine ⟨∅, by simp, fun t ht hYt => ?_⟩
      rw [union_empty]
      refine (key t ht hYt).resolve_left fun h' => ?_
      have := card_le_card h'
      rw [card_erase_of_mem hYt, ht.1] at this
      omega
    · refine ⟨pts N Z, by have := pts_card H N Z; omega, fun t ht hYt => ?_⟩
      rcases key t ht hYt with h' | ⟨p, hp, h1, q, hq, h2, h3⟩
      · have h3 := eq_of_subset_of_card_le h' (by rw [card_erase_of_mem hYt, ht.1, h2])
        rw [← h3] at hZ
        obtain ⟨hne, hZ⟩ := mem_erase.1 hZ
        rw [im_eq] at hYt hZ
        obtain ⟨p, hp, hpY⟩ := mem_image.1 hYt
        obtain ⟨q, hq, hqZ⟩ := mem_image.1 hZ
        exact ⟨p, hp, hpY, q, hq, fun h => hne (by rw [← hqZ, h, hpY]),
          mem_union_right _ ((mem_pts N).2 hqZ)⟩
      · exact ⟨p, hp, h1, q, hq, h2, mem_union_left _ h3⟩
  have h1 : cT N B Y ≤ ∑ p ∈ pts N Y, lnk tr (A ∪ K) p := by
    have : cT N B Y ≤ (univ.filter fun t => In3 N B t ∧ Y ∈ im N t).card := by
      rw [cT, card_filter]
      refine sum_le_sum fun t _ => ?_
      by_cases h : In3 N B t
      swap
      · simp [h]
      by_cases h' : Y ∈ im N t
      · simp [h, h', ct_one (ta_card H.card3) N h' h.1]
      · simp [h', ct_zero N h']
    refine this.trans ?_
    refine le_trans ?_ (card_biUnion_le (s := pts N Y)
      (t := fun p => (At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ q ∈ A ∪ K))
    refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) fun t _ t' _ h => Subtype.ext h
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    obtain ⟨p, hp, h3, h4⟩ := hK2 t h1 h2
    exact mem_biUnion.2 ⟨p, (mem_pts N).2 h3, mem_filter.2 ⟨mem_At.2 hp, h4⟩⟩
  have h2 : ∑ p ∈ pts N Y, lnk tr (A ∪ K) p ≤ (pts N Y).card * (2 * (A.card + 7 * O.card)) := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p _ => (H.lnk_le _ p).trans (Nat.mul_le_mul_left _ ?_)
    exact (card_le_card (erase_subset _ _)).trans ((card_union_le _ _).trans (Nat.add_le_add_left hK _))
  have h3 := Nat.mul_le_mul_right (2 * (A.card + 7 * O.card)) hpY
  omega

/-- **The blocks are paid.** -/
lemma pay {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m N B Y (x Y)) :
    (m : ℚ) * (B.card - wt B.card) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hm : (800 : ℚ) ≤ m := by exact_mod_cast H.m8
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
      unfold wt; omega
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hδ2 : (m : ℚ) * (B.card - wt B.card) ≤ 2 * m := by
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have h23 : ∀ Y ∈ O, sz N Y = 2 ∨ 3 ≤ sz N Y := fun Y hY => by have := hO Y hY; omega
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y := fun Y => by positivity
  have hm40 : (0 : ℚ) ≤ 40 / m := by positivity
  have hO6 : ∀ Y ∈ O, (m : ℚ) - 42 ≤ x Y := fun Y hY => by
    rcases h23 Y hY with h | h
    · exact ((hx Y (hOB hY)).two h).1
    · have := (hx Y (hOB hY)).three h
      have := mul_nonneg hm40 (hT0 Y)
      linarith
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y := fun Y hY => ((hx Y (hSB hY)).one (hS Y hY)).1
  have hOs : (m - 42 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO6
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg hS0
  rw [hsum]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    nlinarith
  by_cases hbb : O.card = 2 ∧ ∀ Y ∈ O, 3 ≤ sz N Y
  · have h1 : (m : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun Y hY => ?_
      have := (hx Y (hOB hY)).three (hbb.2 Y hY)
      have := mul_nonneg hm40 (hT0 Y)
      linarith
    rw [hbb.1] at h1; push_cast at h1
    linarith
  have hO2 : O.card ≤ 1 ∨ ∃ Z ∈ O, O.card = 2 ∧ sz N Z = 2 := by
    by_cases h : O.card ≤ 1
    · exact Or.inl h
    right
    have h2 : O.card = 2 := by omega
    by_contra hc
    push Not at hc
    exact hbb ⟨h2, fun Y hY => (h23 Y hY).resolve_left (hc Y hY h2)⟩
  by_cases hbig : m ≤ 16 * (univ.filter fun p => pa N p ∈ S).card
  · -- many lines cross
    have h1 := cut_all H hbig (not_all H N hB' hSB hS)
    have h2 := cut_us H N hSO
    have h3 : (cC N B S : ℚ) ≤ 4 * ∑ Y ∈ S, x Y := by
      have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
        simp only [cC, cT]
        rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        split_ifs
        · rw [zero_add]
        · rw [sum_const_zero, add_zero]
      have h2' : (cC N B S : ℚ) = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
        rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
      rw [h2', mul_sum]
      exact sum_le_sum fun Y hY => ((hx Y (hSB hY)).one (hS Y hY)).2.2
    have h4 : (15 / 512 * m * m - 3 * m : ℚ) ≤ 4 * ∑ Y ∈ S, x Y + ∑ Y ∈ O, (cT N B Y : ℚ) := by
      have h1' : (15 * (m * m) : ℚ) ≤ 512 * crs tr (univ.filter fun p => pa N p ∈ S) := by exact_mod_cast h1
      have h2' : (crs tr (univ.filter fun p => pa N p ∈ S) : ℚ) ≤ 3 * m + (cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) := by
        exact_mod_cast h2
      linarith
    have hmm : (800 : ℚ) * m ≤ m * m := mul_le_mul_of_nonneg_right hm (by linarith)
    -- a part with three or more bags
    have h5 : ∀ Z ∈ O, 3 ≤ sz N Z → m * (m : ℚ) + 40 * cT N B Z ≤ m * x Z := fun Z hZ h => by
      have h6 := mul_le_mul_of_nonneg_left ((hx Z (hOB hZ)).three h) (show (0 : ℚ) ≤ m by linarith)
      have : (m : ℚ) * (m + 40 / m * cT N B Z) = m * m + 40 * cT N B Z := by field_simp
      linarith
    set s := ∑ Y ∈ S, x Y
    have m0 : (0 : ℚ) < m := by linarith
    refine le_of_mul_le_mul_left (a := (m : ℚ)) ?_ m0
    have hδ3 : (m : ℚ) * (m * (B.card - wt B.card)) ≤ 2 * (m * m) := by nlinarith
    have hms : 0 ≤ (m : ℚ) * s := by positivity
    have hms' : 800 * s ≤ m * s := mul_le_mul_of_nonneg_right hm hSs
    rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
    · rw [card_eq_zero.1 h0, sum_empty] at h4 ⊢
      nlinarith
    · obtain ⟨Z, rfl⟩ := card_eq_one.1 h0
      rw [sum_singleton] at h4 ⊢
      rw [mul_add]
      rcases h23 Z (by simp) with h | h
      · obtain ⟨k1, k2⟩ := (hx Z (hOB (by simp))).two h
        have k3 := mul_le_mul_of_nonneg_left k1 m0.le
        nlinarith
      · have k1 := h5 Z (by simp) h
        nlinarith
    · obtain ⟨Z₁, Z₂, hne, rfl⟩ := card_eq_two.1 h0
      rw [sum_pair hne] at h4 ⊢
      rw [mul_add, mul_add]
      rcases h23 Z₁ (by simp) with h | h <;> rcases h23 Z₂ (by simp) with h' | h'
      · obtain ⟨k1, k2⟩ := (hx Z₁ (hOB (by simp))).two h
        obtain ⟨l1, l2⟩ := (hx Z₂ (hOB (by simp))).two h'
        have k3 := mul_le_mul_of_nonneg_left k1 m0.le
        have l3 := mul_le_mul_of_nonneg_left l1 m0.le
        nlinarith
      · obtain ⟨k1, k2⟩ := (hx Z₁ (hOB (by simp))).two h
        have k3 := mul_le_mul_of_nonneg_left k1 m0.le
        have l3 := h5 Z₂ (by simp) h'
        nlinarith
      · obtain ⟨l1, l2⟩ := (hx Z₂ (hOB (by simp))).two h'
        have l3 := mul_le_mul_of_nonneg_left l1 m0.le
        have k3 := h5 Z₁ (by simp) h
        nlinarith
      · have k3 := h5 Z₁ (by simp) h
        have l3 := h5 Z₂ (by simp) h'
        have := hT0 Z₁
        have := hT0 Z₂
        nlinarith
  · -- few points in single bags
    have h1 : ∀ Y ∈ S, (m / 2 - 56 * O.card : ℚ) ≤ x Y := fun Y hY => by
      have h2 := T_small H N hSO hO2 (hS Y hY)
      have h3 : (2 * cT N B Y : ℚ) ≤ m + 112 * O.card := by
        exact_mod_cast (by omega : 2 * cT N B Y ≤ m + 112 * O.card)
      have := ((hx Y (hSB hY)).one (hS Y hY)).2.1
      linarith
    have h2 : (m / 2 - 56 * O.card : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h1
    have hm0 : ∀ k : ℕ, k ≤ S.card → (m / 2 - 56 * O.card : ℚ) * k ≤ ∑ Y ∈ S, x Y := by
      intro k hk
      refine le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) ?_) h2
      have : (O.card : ℚ) ≤ 2 := by exact_mod_cast hj
      linarith
    rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0 <;>
      rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> rw [h0] at hOs hm0 <;> push_cast at hOs hm0
    · have := hm0 3 (by omega)
      push_cast at this; linarith
    · have := hm0 4 (by omega)
      push_cast at this; linarith
    · have := hm0 2 (by omega)
      push_cast at this; linarith
    · have := hm0 3 (by omega)
      push_cast at this; linarith
    · linarith
    · have := hm0 2 (by omega)
      push_cast at this; linarith

end

end ReflMap
