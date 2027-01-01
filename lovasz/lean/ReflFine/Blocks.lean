import ReflFine.Share

/-! Lines between a set of points and its complement, and the lines of a block at single bags. -/

namespace ReflFine

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

/-- the lines with points in and outside `A` -/
noncomputable def crs (tr : T → Finset P) (A : Finset P) : ℕ :=
  (univ.filter fun t => (∃ p ∈ tr t, p ∈ A) ∧ ∃ p ∈ tr t, p ∉ A).card

/-- the number of bags of one kind -/
noncomputable def gc (tr : T → Finset P) (bag : P → V) (L : ℕ) (M₀ M₁ : Finset P) (P₀ : P) (i : Fin 5) : ℕ :=
  (univ.filter fun v => kd tr bag L M₀ M₁ P₀ v = i).card

lemma sum_gc (f : V → ℚ) (c : Fin 5 → ℚ) (h : ∀ v, f v ≤ c (kd tr bag L M₀ M₁ P₀ v)) :
    ∑ v, f v ≤ ∑ i, gc tr bag L M₀ M₁ P₀ i * c i := by
  rw [← sum_fiberwise univ (kd tr bag L M₀ M₁ P₀) f]
  refine sum_le_sum fun i _ => ?_
  rw [gc, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun v hv => ?_
  rw [← (mem_filter.1 hv).2]; exact h v

lemma sum_bags (f : P → ℚ) : ∑ p, f p = ∑ v, ∑ p ∈ fb bag v, f p :=
  (sum_fiberwise univ bag f).symm

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L) (N : Normal (ta tr bag))
include H

omit H in
lemma sum_cn (i : Fin 5) : ∑ Y, cn N L M₀ M₁ P₀ Y i = gc tr bag L M₀ M₁ P₀ i := by
  rw [gc, card_eq_sum_card_fiberwise (f := N.π) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun Y _ => ?_
  rw [cn, ki]; congr 1; ext v; simp only [mem_filter, mem_univ, true_and]; tauto

omit H in
lemma gc0 : gc tr bag L M₀ M₁ P₀ 0 ≤ 1 := by
  rw [gc, card_le_one]
  intro v hv w hw
  rw [kd_zero (mem_filter.1 hv).2, kd_zero (mem_filter.1 hw).2]

lemma gc1 : gc tr bag L M₀ M₁ P₀ 1 + 2 ≤ L := by
  have h : univ.filter (fun v => kd tr bag L M₀ M₁ P₀ v = 1) ⊆ (M₀ ∩ M₁).image bag := by
    intro v hv
    have hv := (mem_filter.1 hv).2
    rcases H.kind v with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
    · rw [hv] at e; exact absurd e (by decide)
    · obtain ⟨y, x, x', y0, y1, -, -, -, -, e⟩ := h
      exact mem_image.2 ⟨y, mem_inter.2 ⟨y0, y1⟩, mem_fb.1 (by rw [e]; simp)⟩
    all_goals rw [hv] at e; exact absurd e (by decide)
  have := (card_le_card h).trans card_image_le
  have := H.cJ
  rw [gc]; omega

lemma cn1 (Y : N.P) : cn N L M₀ M₁ P₀ Y 1 + 2 ≤ L := by
  have h1 := gc1 H
  have h2 := sum_cn (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀) N 1
  have h3 := single_le_sum (f := fun Y => cn N L M₀ M₁ P₀ Y 1) (fun _ _ => Nat.zero_le _) (mem_univ Y)
  omega

/-- The pairs. -/
lemma gc_pairs : 2 * gc tr bag L M₀ M₁ P₀ 2 + 2 * gc tr bag L M₀ M₁ P₀ 3 + 4 * gc tr bag L M₀ M₁ P₀ 1 ≤
    M₀.card + M₁.card := by
  have h := sum_gc (tr := tr) (bag := bag) (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀)
    (fun v => -((fb bag v ∩ M₀).card + (fb bag v ∩ M₁).card : ℚ)) ![0, -4, -2, -2, 0] (by
      intro v
      have n1 : (0 : ℚ) ≤ (fb bag v ∩ M₀).card := by positivity
      have n2 : (0 : ℚ) ≤ (fb bag v ∩ M₁).card := by positivity
      rcases H.kind v with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
        simp only [Matrix.cons_val]
      · linarith
      · rw [h.card.2.1, h.card.2.2]; norm_num
      · rw [h.card.2]; push_cast; linarith
      · rw [h.card.2]; push_cast; linarith
      · linarith)
  have e : ∀ X : Finset P, ∑ v, ((fb bag v ∩ X).card : ℚ) = X.card := by
    intro X
    have h1 := sum_bags (bag := bag) fun p => if p ∈ X then (1 : ℚ) else 0
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h1
    rw [show X.card = (univ.filter fun p => p ∈ X).card by congr 1; ext; simp, h1]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
  rw [sum_neg_distrib, sum_add_distrib, e, e, Fin.sum_univ_five] at h
  simp only [Matrix.cons_val] at h
  have : (2 * gc tr bag L M₀ M₁ P₀ 2 + 2 * gc tr bag L M₀ M₁ P₀ 3 + 4 * gc tr bag L M₀ M₁ P₀ 1 : ℚ) ≤
    M₀.card + M₁.card := by linarith
  exact_mod_cast this

/-- The number of lines that are not usable. -/
lemma nU : (univ.filter fun t => ¬ Us tr bag t).card ≤ 2 * m + 2 + 2 * L := by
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
  have h2 := sum_gc (tr := tr) (bag := bag) (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀)
    (fun v => ∑ p ∈ fb bag v, (mates tr bag p : ℚ)) ![24, 12, 4, 4, 0] (by
      intro v
      have key : ∑ p ∈ fb bag v, (mates tr bag p : ℚ) ≤ ((fb bag v).card * (2 * ((fb bag v).card - 1)) : ℕ) := by
        rw [← smul_eq_mul]
        have := sum_le_card_nsmul (fb bag v) (fun p => mates tr bag p) (2 * ((fb bag v).card - 1))
          fun p hp => by have := mates_le H p; rwa [mem_fb.1 hp] at this
        exact_mod_cast this
      refine key.trans ?_
      rcases H.kind v with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
        simp only [Matrix.cons_val]
      · have := (fb_card H v).1
        interval_cases (fb bag v).card <;> norm_num
      · rw [h.card.1]; norm_num
      · rw [h.card.1]; norm_num
      · rw [h.card.1]; norm_num
      · rw [h.card]; norm_num)
  rw [← sum_bags, Fin.sum_univ_five] at h2
  simp only [Matrix.cons_val] at h2
  have h3 := gc_pairs H
  have h4 := gc0 (tr := tr) (bag := bag) (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀)
  have h5 := gc1 H
  have h6 := H.cM
  have h2' : ∑ p, mates tr bag p ≤ gc tr bag L M₀ M₁ P₀ 0 * 24 + gc tr bag L M₀ M₁ P₀ 1 * 12 +
      gc tr bag L M₀ M₁ P₀ 2 * 4 + gc tr bag L M₀ M₁ P₀ 3 * 4 + gc tr bag L M₀ M₁ P₀ 4 * 0 := by
    exact_mod_cast h2
  omega

/-- The usable lines that cross. -/
lemma cut_us {B S O : Finset N.P} (hSO : S ∪ O = B) :
    crs tr (univ.filter fun p => pa N p ∈ S) ≤ 2 * m + 2 + 2 * L + (cC N B S + ∑ Y ∈ O, cT N B Y) := by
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

/-- Every part has a point with many usable lines. -/
lemma good_pt (Y : N.P) : ∃ p ∈ pts N Y, 2 * un tr bag p ≤ m + 4 * L + 10 := by
  obtain ⟨v, rfl⟩ := N.surj Y
  have hL := H.cJ
  by_cases h : kd tr bag L M₀ M₁ P₀ v = 0
  · refine ⟨P₀, (mem_pts N).2 (by rw [pa, kd_zero h]), ?_⟩
    have := H.pole₀; have := H.cM
    omega
  · obtain ⟨p, hp⟩ := card_pos.1 (fb_card H v).2
    refine ⟨p, (mem_pts N).2 (by rw [pa, mem_fb.1 hp]), ?_⟩
    have h1 := mates_le H p
    rw [mem_fb.1 hp] at h1
    have h2 := fb_card' H h
    have h3 := H.ov p
    rw [un_eq p H.card3]; omega

/-- Not almost all points are in the single bags of a block. -/
lemma not_all {B S : Finset N.P} (hB : B ∈ N.𝓑) (hSB : S ⊆ B) (hS : ∀ Y ∈ S, sz N Y = 1) :
    (m - 3) / 5 ≤ (univ.filter fun p => pa N p ∈ S)ᶜ.card := by
  by_contra hc
  push Not at hc
  have hL : 20 * L + 3 ≤ m := by
    have h1 := H.hL; have h2 := H.hQ
    by_cases h : L ≤ 9
    · omega
    · nlinarith
  set A := univ.filter fun p => pa N p ∈ S with hA
  have hall : ∀ Y : N.P, Y ∈ B := by
    intro Y
    by_cases hY : Y ∈ S
    · exact hSB hY
    obtain ⟨p, hp, hu⟩ := good_pt H N Y
    have hpY := (mem_pts N).1 hp
    have h1 := H.lnk_le Aᶜ p
    have h2 : (Aᶜ.erase p).card + 1 = Aᶜ.card := card_erase_add_one (by
      rw [mem_compl, hA, mem_filter, hpY]; exact fun h => hY h.2)
    have h3 : ((At tr p).filter fun t => ¬ Us tr bag t).card +
        ((At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ q ∈ Aᶜ).card < (At tr p).card := by
      rw [H.deg]
      change un tr bag p + lnk tr Aᶜ p < m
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

/-- The block lines at a single bag. Here `e` bounds the points of a part with two bags, if there are two
parts with more than one bag. -/
lemma T_small {B S O : Finset N.P} (hSO : S ∪ O = B) {e : ℕ}
    (hO : O.card ≤ 1 ∨ ∃ Z ∈ O, O.card = 2 ∧ (pts N Z).card ≤ e)
    {Y : N.P} (hYS : Y ∈ S) :
    (cT N B Y : ℚ) ≤ (pts N Y).card *
      (2 * ((univ.filter fun p => pa N p ∈ S).card + e - (pts N Y).card)) := by
  set A := univ.filter fun p => pa N p ∈ S with hA
  obtain ⟨K, hK, hK2⟩ : ∃ K : Finset P, K.card ≤ e ∧ ∀ t, In3 N B t → Y ∈ im N t →
      ∃ p ∈ tr t.1, pa N p = Y ∧ ∃ q ∈ tr t.1, pa N q ≠ Y ∧ q ∈ A ∪ K := by
    have key : ∀ t : TU tr bag, In3 N B t → Y ∈ im N t → (im N t).erase Y ⊆ O ∨
        ∃ p ∈ tr t.1, pa N p = Y ∧ ∃ q ∈ tr t.1, pa N q ≠ Y ∧ q ∈ A := by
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
      refine ⟨p, hp, hpY, q, hq, by rw [hqZ]; exact hne, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [hqZ]; rw [← hSO, mem_union] at hZB; exact hZB.resolve_right hZO
    rcases hO with h | ⟨Z, hZ, h2, hz⟩
    · refine ⟨∅, by simp, fun t ht hYt => ?_⟩
      rw [union_empty]
      refine (key t ht hYt).resolve_left fun h' => ?_
      have := card_le_card h'
      rw [card_erase_of_mem hYt, ht.1] at this
      omega
    · refine ⟨pts N Z, hz, fun t ht hYt => ?_⟩
      rcases key t ht hYt with h' | ⟨p, hp, h1, q, hq, h2, h3⟩
      · have h3 := eq_of_subset_of_card_le h' (by rw [card_erase_of_mem hYt, ht.1, h2])
        rw [← h3] at hZ
        obtain ⟨hne, hZ⟩ := mem_erase.1 hZ
        rw [im_eq] at hYt hZ
        obtain ⟨p, hp, hpY⟩ := mem_image.1 hYt
        obtain ⟨q, hq, hqZ⟩ := mem_image.1 hZ
        exact ⟨p, hp, hpY, q, hq, by rw [hqZ]; exact hne, mem_union_right _ ((mem_pts N).2 hqZ)⟩
      · exact ⟨p, hp, h1, q, hq, h2, mem_union_left _ h3⟩
  have h1 : cT N B Y ≤ ∑ p ∈ pts N Y, lnk tr ((A ∪ K) \ pts N Y) p := by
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
      (t := fun p => (At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ q ∈ (A ∪ K) \ pts N Y))
    refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) fun t _ t' _ h => Subtype.ext h
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    obtain ⟨p, hp, h3, q, hq, h4, h5⟩ := hK2 t h1 h2
    exact mem_biUnion.2 ⟨p, (mem_pts N).2 h3, mem_filter.2 ⟨mem_At.2 hp, q, hq,
      fun h => h4 (h ▸ h3), mem_sdiff.2 ⟨h5, fun h => h4 ((mem_pts N).1 h)⟩⟩⟩
  have h2 : pts N Y ⊆ A := fun p hp => mem_filter.2 ⟨mem_univ _, by rw [(mem_pts N).1 hp]; exact hYS⟩
  have h3 := card_sdiff_add_card_eq_card (h2.trans (subset_union_left (s₂ := K)))
  have h4 := card_union_le A K
  have h5 : ∑ p ∈ pts N Y, lnk tr ((A ∪ K) \ pts N Y) p ≤
      (pts N Y).card * (2 * ((A ∪ K) \ pts N Y).card) := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => H.lnk_le' _ p
  have h6 : (cT N B Y : ℚ) ≤ (pts N Y).card * (2 * ((A ∪ K) \ pts N Y).card) := by
    exact_mod_cast h1.trans h5
  refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h7 : (((A ∪ K) \ pts N Y).card : ℚ) + (pts N Y).card ≤ A.card + e := by
    exact_mod_cast (by omega : ((A ∪ K) \ pts N Y).card + (pts N Y).card ≤ A.card + e)
  linarith

end

end ReflFine
