import ReflMini.Few

/-! Every block is paid by its parts. -/

namespace ReflMini

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open ReflFine hiding Sy hh ff al Sh
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) (N : Normal (ta tr bag))
include H

/-- The usable lines that cross the border of a block. -/
lemma cut_all {B S O : Finset N.P} (hB : B ∈ N.𝓑) (hSO : S ∪ O = B) :
    crs tr (psum N B) ≤ M₀.card + M₁.card + 8 + 2 * L + (HardCase.cC N B S + ∑ Y ∈ O, cF N B Y) := by
  have h1 := cutW (τ := ta tr bag) N hB hSO
  have h2 := nU H
  refine le_trans ?_ (Nat.add_le_add h2 h1)
  rw [crs, ← card_filter_add_card_filter_not fun t => ¬ Us tr bag t]
  refine Nat.add_le_add (card_le_card fun t ht => ?_) ?_
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩
  · refine card_le_card_of_surjOn (Subtype.val) fun t ht => ?_
    simp only [coe_filter, mem_filter, mem_univ, true_and, not_not, Set.mem_ofPred_eq, mem_psum] at ht
    obtain ⟨⟨⟨p, hp, hpS⟩, q, hq, hqS⟩, hu⟩ := ht
    refine ⟨⟨t, hu⟩, ?_, rfl⟩
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨⟨bag p, mem_image_of_mem _ hp, hpS⟩, bag q, mem_image_of_mem _ hq, hqS⟩

omit H in
lemma cT_cF (B : Finset N.P) (Y : N.P) : cT N B Y + cF N B Y ≤ ∑ t, ct N Y t := by
  rw [cT, cF, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h : In3 N B t
  · rw [if_pos h, if_neg, add_zero]
    rintro ⟨h1, -⟩
    rw [inter_eq_left.2 h.2] at h1
    have := h.1
    rw [h1, card_singleton] at this
    omega
  · rw [if_neg h, zero_add]
    split_ifs with h1
    · refine (ct_pos N).2 ?_
      have : Y ∈ im N t ∩ B := by rw [h1.1]; simp
      exact (mem_inter.1 this).1
    · exact Nat.zero_le _

/-- A block line at a part `Y` has two other parts of the block. -/
lemma in3_other {B : Finset N.P} {t : TU tr bag} (h : In3 N B t) {Y : N.P} (hY : Y ∈ im N t) {Z : N.P} :
    ∃ Z' ∈ im N t, Z' ≠ Y ∧ Z' ≠ Z ∧ Z' ∈ B := by
  have h1 : 0 < (((im N t).erase Y).erase Z).card := by
    have := card_erase_of_mem hY
    have := pred_card_le_card_erase (s := (im N t).erase Y) (a := Z)
    have := h.1
    omega
  obtain ⟨Z', hZ'⟩ := card_pos.1 h1
  obtain ⟨a, b⟩ := mem_erase.1 hZ'
  obtain ⟨b, c⟩ := mem_erase.1 b
  exact ⟨Z', c, b, a, h.2 c⟩

/-- The single bags, if they have few points. -/
lemma few_pay {B S O : Finset N.P} (hSO : S ∪ O = B) (hdis : Disjoint S O) (hS : ∀ Y ∈ S, sz N Y = 1)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m L C M₀ M₁ P₀ N B Y (x Y)) (ha : (25 ≤ m ∧ (psum N S).card ≤ 15) ∨ (m = 23 ∧ (psum N S).card ≤ 12)) :
    (O = ∅ → 3 ≤ S.card → (m : ℚ) ≤ ∑ Y ∈ S, x Y) ∧
    (O = ∅ → 4 ≤ S.card → S.card % 2 = 0 → (2 * m : ℚ) ≤ ∑ Y ∈ S, x Y) ∧
    (∀ Z, O = {Z} → 2 ≤ S.card → (9 / 2 : ℚ) ≤ ∑ Y ∈ S, x Y) ∧
    (∀ Z, O = {Z} → 3 ≤ S.card → S.card % 2 = 1 → (m + 9 / 2 : ℚ) ≤ ∑ Y ∈ S, x Y) ∧
    (∀ Z Z', Z ≠ Z' → O = {Z, Z'} → sz N Z = 2 → cn N L M₀ M₁ P₀ Z 0 = 0 → 2 ≤ S.card → S.card % 2 = 0 → (9 / 2 : ℚ) ≤ ∑ Y ∈ S, x Y) ∧
    (∀ Z Z', Z ≠ Z' → O = {Z, Z'} → sz N Z = 2 → sz N Z' = 2 → 2 ≤ S.card →
      (9 / 2 : ℚ) ≤ ∑ Y ∈ S, x Y ∧ (cn N L M₀ M₁ P₀ Z 0 + cn N L M₀ M₁ P₀ Z' 0 = 0 → (9 : ℚ) ≤ ∑ Y ∈ S, x Y)) := by
  have hm : (23 : ℚ) ≤ m := (nine H).1
  have ha' : ((25 : ℚ) ≤ m ∧ (psum N S).card ≤ 15) ∨ ((23 : ℚ) ≤ m ∧ (psum N S).card ≤ 12) :=
    ha.imp (fun h => ⟨by exact_mod_cast h.1, h.2⟩) fun h => ⟨hm, h.2⟩
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have c1 : ∀ R : Finset N.P, ∑ Y ∈ R, cn N L M₀ M₁ P₀ Y 0 ≤ 1 := fun R =>
    (sum_le_sum_of_subset (subset_univ R)).trans ((sum_cn N 0).le.trans gc0)
  have hL : L = 2 := by have := H.ok.nums; omega
  have e0 : ∀ U : Finset P, ∑ u ∈ (∅ : Finset P), (nX tr U u).card ≤ 0 * (U.card + 2) := by simp
  have cS := c1 S
  have inS : ∀ {Y : N.P}, Y ∈ B → Y ∉ O → Y ∈ S := fun h h' => by
    rw [← hSO, mem_union] at h; exact h.resolve_right h'
  have hpt : ∀ Z, sz N Z = 2 → (pts N Z).card ≤ 4 + 2 * cn N L M₀ M₁ P₀ Z 0 := fun Z h => by
    have := pts_sz H N Z; rw [h] at this; omega
  have hnb : ∀ Z, sz N Z = 2 → ∀ U : Finset P, ∑ u ∈ pts N Z, (nX tr U u).card ≤
      (2 + cn N L M₀ M₁ P₀ Z 0) * (U.card + 2) := fun Z h U => by
    have := nX_part H N Z U; rwa [h, show U.card + L = U.card + 2 by omega] at this
  have cpair : ∀ Z Z', Z ≠ Z' → O = {Z, Z'} → ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 + (cn N L M₀ M₁ P₀ Z 0 +
      cn N L M₀ M₁ P₀ Z' 0) ≤ 1 := fun Z Z' hne e => by
    have := c1 (S ∪ O)
    rwa [sum_union hdis, e, sum_pair hne] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl hb
    rw [union_empty] at hSO
    obtain ⟨s, p, c, A, D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := few H N hSB hS x hx (X := psum N S) (E := ∅) (κ := 1) (e := 0) (e' := 0)
      (by simp) (by simp) e0 fun Y hY => cT_one H N (fun p hp => mem_psum.2 (by rw [hSO]; exact hp)) Y
    refine le_trans (num0 (s := s) (p := p) (c := c) ha' h3 h4 (by omega) h5 h6 ?_ ?_ ?_ ?_ (by omega)) h11
    · push_cast at h7; linarith
    · push_cast at h8; linarith
    · push_cast at h9; linarith
    · push_cast at h10; linarith
  · rintro rfl hb hb2
    rw [union_empty] at hSO
    obtain ⟨s, p, c, A, D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := few H N hSB hS x hx (X := psum N S) (E := ∅) (κ := 1) (e := 0) (e' := 0)
      (by simp) (by simp) e0 fun Y hY => cT_one H N (fun p hp => mem_psum.2 (by rw [hSO]; exact hp)) Y
    refine le_trans (num0' (s := s) (p := p) (c := c) ha' h3 h4 (by omega) h5 h6 ?_ ?_ ?_ ?_ (by omega) (by omega)) h11
    · push_cast at h7; linarith
    · push_cast at h8; linarith
    · push_cast at h9; linarith
    · push_cast at h10; linarith
  · rintro Z rfl hb
    obtain ⟨s, p, c, A, D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := few H N hSB hS x hx (X := psum N S) (E := ∅) (κ := 2) (e := 0) (e' := 0)
      (by simp) (by simp) e0 fun Y hY => cT_two H N fun t ht hYt => by
        obtain ⟨Z', a1, a2, a3, a4⟩ := in3_other H N ht hYt (Z := Z)
        exact ⟨Z', a1, a2, fun q hq => mem_psum.2 (by rw [hq]; exact inS a4 (by simpa using a3))⟩
    refine le_trans (num1 (s := s) (p := p) (c := c) ha' h3 h4 (by omega) h5 h6 ?_ ?_ ?_ ?_ (by omega)) h11
    · push_cast at h7; linarith
    · push_cast at h8; linarith
    · push_cast at h9; linarith
    · push_cast at h10; linarith
  · rintro Z rfl hb hb2
    obtain ⟨s, p, c, A, D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := few H N hSB hS x hx (X := psum N S) (E := ∅) (κ := 2) (e := 0) (e' := 0)
      (by simp) (by simp) e0 fun Y hY => cT_two H N fun t ht hYt => by
        obtain ⟨Z', a1, a2, a3, a4⟩ := in3_other H N ht hYt (Z := Z)
        exact ⟨Z', a1, a2, fun q hq => mem_psum.2 (by rw [hq]; exact inS a4 (by simpa using a3))⟩
    refine le_trans (num1' (s := s) (p := p) (c := c) ha' h3 h4 (by omega) h5 h6 ?_ ?_ ?_ ?_ (by omega) (by omega)) h11
    · push_cast at h7; linarith
    · push_cast at h8; linarith
    · push_cast at h9; linarith
    · push_cast at h10; linarith
  · intro Z Z' hne e hZ h0 hb hb2
    have cp := cpair Z Z' hne e
    have hκ : ∀ Y ∈ S, cT N B Y ≤ 2 * ∑ p ∈ pts N Y, (nX tr ((psum N S ∪ pts N Z) \ pts N Y) p).card :=
      fun Y hY => cT_two H N fun t ht hYt => by
        obtain ⟨Z₁, a1, a2, a3, a4⟩ := in3_other H N ht hYt (Z := Z')
        refine ⟨Z₁, a1, a2, fun q hq => ?_⟩
        by_cases h : Z₁ = Z
        · exact mem_union_right _ ((mem_pts N).2 (hq.trans h))
        · exact mem_union_left _ (mem_psum.2 (by rw [hq]; exact inS a4 (by rw [e]; simp [h, a3])))
    obtain ⟨s, p, c, A, D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := few H N hSB hS x hx (κ := 2) rfl (hpt Z hZ) (hnb Z hZ) hκ
    rw [h0] at h7 h8 h9 h10
    refine le_trans (num3 (s := s) (p := p) (c := c) ha' h3 h4 (by omega) h5 h6 ?_ ?_ ?_ ?_ (by omega) (by omega)) h11
    · push_cast at h7; linarith
    · push_cast at h8; linarith
    · push_cast at h9; linarith
    · push_cast at h10; linarith
  · intro Z Z' hne e hZ hZ' hb
    have cp := cpair Z Z' hne e
    have hκ : ∀ Y ∈ S, cT N B Y ≤ 1 * ∑ p ∈ pts N Y, (nX tr ((psum N S ∪ (pts N Z ∪ pts N Z')) \ pts N Y) p).card :=
      fun Y hY => cT_one H N (fun q hq => by
        by_cases h : pa N q ∈ S
        · exact mem_union_left _ (mem_psum.2 h)
        · have : pa N q ∈ O := by rw [← hSO, mem_union] at hq; exact hq.resolve_left h
          rw [e, mem_insert, mem_singleton] at this
          exact mem_union_right _ (mem_union.2 (this.imp (mem_pts N).2 (mem_pts N).2))) Y
    have hE : ∀ U : Finset P, ∑ u ∈ pts N Z ∪ pts N Z', (nX tr U u).card ≤
        (4 + (cn N L M₀ M₁ P₀ Z 0 + cn N L M₀ M₁ P₀ Z' 0)) * (U.card + 2) := fun U => by
      have k1 := hnb Z hZ U
      have k2 := hnb Z' hZ' U
      have k3 : ∑ u ∈ pts N Z ∪ pts N Z', (nX tr U u).card ≤ ∑ u ∈ pts N Z, (nX tr U u).card +
          ∑ u ∈ pts N Z', (nX tr U u).card := by
        rw [← sum_union_inter]; exact Nat.le_add_right _ _
      refine k3.trans ((Nat.add_le_add k1 k2).trans (le_of_eq ?_))
      ring
    obtain ⟨s, p, c, A, D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := few H N hSB hS x hx (κ := 1)
      (e := 8 + 2 * (cn N L M₀ M₁ P₀ Z 0 + cn N L M₀ M₁ P₀ Z' 0)) rfl
      ((card_union_le _ _).trans (by have := hpt Z hZ; have := hpt Z' hZ'; omega)) hE hκ
    rcases (by omega : cn N L M₀ M₁ P₀ Z 0 + cn N L M₀ M₁ P₀ Z' 0 = 0 ∨
      cn N L M₀ M₁ P₀ Z 0 + cn N L M₀ M₁ P₀ Z' 0 = 1) with h0 | h0 <;> rw [h0] at h7 h8 h9 h10
    · have k : (9 : ℚ) ≤ ∑ Y ∈ S, x Y := by
        refine le_trans (num2 (s := s) (p := p) (c := c) ha' h3 h4 (by omega) h5 h6 ?_ ?_ ?_ ?_ (by omega)) h11
        · push_cast at h7; linarith
        · push_cast at h8; linarith
        · push_cast at h9; linarith
        · push_cast at h10; linarith
      exact ⟨by linarith, fun _ => k⟩
    · refine ⟨le_trans (num2' (s := s) (p := p) (c := c) ha' h3 h4 (by omega) h5 h6 ?_ ?_ ?_ ?_ (by omega)) h11, fun h => by omega⟩
      · push_cast at h7; linarith
      · push_cast at h8; linarith
      · push_cast at h9; linarith
      · push_cast at h10; linarith

/-- The part with `C`. -/
lemma cn_part {Y : N.P} (h : cn N L M₀ M₁ P₀ Y 0 ≠ 0) : pa N P₀ = Y := by
  obtain ⟨v, hv⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  obtain ⟨h1, h2⟩ := mem_filter.1 hv
  rw [pa, ← kd_zero h2]
  exact (mem_filter.1 h1).2

set_option maxHeartbeats 4000000 in
/-- **The blocks are paid.** -/
lemma pay {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Sh tr bag m L C M₀ M₁ P₀ N B Y (x Y)) :
    (m : ℚ) * (B.card - wt B.card) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hm : (23 : ℚ) ≤ m := (nine H).1
  have hL : L = 2 := by have := H.ok.nums; omega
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
  have hδ1 : B.card % 2 = 1 → (m : ℚ) * (B.card - wt B.card) = m := fun h => by
    rcases hδ with ⟨h', -⟩ | ⟨-, h'⟩
    · rw [h', mul_one]
    · omega
  have h23 : ∀ Y ∈ O, sz N Y = 2 ∨ 3 ≤ sz N Y := fun Y hY => by have := hO Y hY; omega
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y := fun Y => by positivity
  have three : ∀ Z ∈ O, 3 ≤ sz N Z → (m : ℚ) + 1 / 12 * cT N B Z ≤ x Z := fun Z hZ h => (hx Z (hOB hZ)).three h
  have cn01 : ∀ Y, cn N L M₀ M₁ P₀ Y 0 = 0 ∨ cn N L M₀ M₁ P₀ Y 0 = 1 := fun Y => by
    have : cn N L M₀ M₁ P₀ Y 0 ≤ 1 :=
      (single_le_sum (f := fun Y => cn N L M₀ M₁ P₀ Y 0) (fun _ _ => Nat.zero_le _) (mem_univ Y)).trans
        ((sum_cn N 0).le.trans gc0)
    omega
  have hO6 : ∀ Y ∈ O, (m : ℚ) - 9 / 2 ≤ x Y := fun Y hY => by
    rcases h23 Y hY with h | h
    · rcases cn01 Y with h' | h'
      · exact (hx Y (hOB hY)).two h h'
      · have := (hx Y (hOB hY)).twoC h h'
        linarith
    · have := three Y hY h
      have := hT0 Y
      linarith
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y := fun Y hY => ((hx Y (hSB hY)).one (hS Y hY)).1
  have hOs : (m - 9 / 2 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO6
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg hS0
  rw [hsum]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    have := mul_le_mul_of_nonneg_left this (show (0 : ℚ) ≤ m - 9 / 2 by linarith)
    linarith
  by_cases hbb : O.card = 2 ∧ ∀ Y ∈ O, 3 ≤ sz N Y
  · have h1 : (m : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun Y hY => ?_
      have := three Y hY (hbb.2 Y hY)
      have := hT0 Y
      linarith
    rw [hbb.1] at h1; push_cast at h1
    linarith
  -- two parts with more than one bag and an odd number of parts
  by_cases hodd : O.card = 2 ∧ B.card % 2 = 1
  · obtain ⟨h0, h1⟩ := hodd
    rw [hδ1 h1]; rw [h0] at hOs; push_cast at hOs; linarith
  -- two other parts, one of them with two bags
  have hpair : O.card = 2 → ∃ Z Z', Z ≠ Z' ∧ O = {Z, Z'} ∧ sz N Z = 2 := fun h0 => by
    obtain ⟨Z₁, Z₂, hne, e⟩ := card_eq_two.1 h0
    rcases h23 Z₁ (by rw [e]; simp) with h | h
    · exact ⟨Z₁, Z₂, hne, e, h⟩
    rcases h23 Z₂ (by rw [e]; simp) with h' | h'
    · exact ⟨Z₂, Z₁, hne.symm, by rw [e, pair_comm], h'⟩
    · exact absurd ⟨h0, fun Y hY => by
        rw [e] at hY
        rcases mem_insert.1 hY with rfl | hY
        · exact h
        · rw [mem_singleton.1 hY]; exact h'⟩ hbb
  have n12 : O.card = 2 → 2 ≤ S.card ∧ S.card % 2 = 0 := by
    clear * - hodd hcard hB3
    omega
  by_cases hbig : (25 ≤ m ∧ (psum N S).card ≤ 15) ∨ (m = 23 ∧ (psum N S).card ≤ 12)
  · -- few points in single bags
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := few_pay H N hSO hdis hS x hx hbig
    rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
    · have e := card_eq_zero.1 h0
      have hO0 : ∑ Y ∈ O, x Y = 0 := by rw [e, sum_empty]
      rw [hO0, add_zero]
      rcases Nat.mod_two_eq_zero_or_one B.card with h | h
      · exact hδ2.trans (f2 e (by omega) (by omega))
      · rw [hδ1 h]; exact f1 e (by omega)
    · obtain ⟨Z, e⟩ := card_eq_one.1 h0
      rw [h0] at hOs; push_cast at hOs
      rcases Nat.mod_two_eq_zero_or_one B.card with h | h
      · have := f4 Z e (by omega) (by omega)
        linarith
      · have := f3 Z e (by omega)
        rw [hδ1 h]; linarith
    · obtain ⟨n1, n2⟩ := n12 h0
      obtain ⟨Z, Z', hne, e, hZ⟩ := hpair h0
      have l1 := hO6 Z (by rw [e]; simp)
      have l2 := hO6 Z' (by rw [e]; simp)
      have hse : ∑ Y ∈ O, x Y = x Z + x Z' := by rw [e, sum_pair hne]
      rw [hse]
      rcases h23 Z' (by rw [e]; simp) with h | h
      · obtain ⟨g1, g2⟩ := f6 Z Z' hne e hZ h n1
        rcases cn01 Z with q | q
        · rcases cn01 Z' with q' | q'
          · have := g2 (by omega)
            linarith
          · have := (hx Z' (hOB (by rw [e]; simp))).twoC h q'
            linarith
        · have := (hx Z (hOB (by rw [e]; simp))).twoC hZ q
          linarith
      · have l3 := three Z' (by rw [e]; simp) h
        have l4 := hT0 Z'
        rcases cn01 Z with q | q
        · have := f5 Z Z' hne e hZ q n1 n2
          linarith
        · have := (hx Z (hOB (by rw [e]; simp))).twoC hZ q
          linarith
  -- many lines cross
  have m23 : m = 23 ∨ 25 ≤ m := H.ok.2.2.1
  have hS' : ∀ Y ∈ B, sz N Y = 1 → Y ∈ S := fun Y hY h => by
    rw [← hSO] at hY
    rcases mem_union.1 hY with h' | h'
    · exact h'
    · have := hO Y h'; omega
  have hYO : (univ.filter fun p => pa N p ∈ B ∧ pa N p ∉ S) = psum N O := by
    ext p
    rw [mem_filter, mem_psum, ← hSO, mem_union]
    exact ⟨fun h => h.2.1.resolve_left h.2.2, fun h => ⟨mem_univ _, Or.inr h, fun h' =>
      disjoint_left.1 hdis h' h⟩⟩
  have hQO : (univ.filter fun p => pa N p ∉ B) = (psum N B)ᶜ := by
    ext p; rw [mem_filter, mem_compl, mem_psum]; simp
  have hBS : B \ S = O := by rw [← hSO, union_sdiff_cancel_left hdis]
  have hout := outside H N hB' hSB hS hS' hQO.symm hYO.symm
  rw [hBS] at hout
  have hcO : (psum N O).card + (psum N S).card = (psum N B).card := by
    rw [card_psum, card_psum, card_psum, ← hSO, sum_union hdis, add_comm]
  have hcB := card_add_card_compl (psum N B)
  have hcS := card_add_card_compl (psum N S)
  have h2 : crs tr (psum N S) ≤ _ := cut_us H N hSO
  have hI : (M₀.card + M₁.card + 6 : ℚ) ≤ 2 * m := by exact_mod_cast H.cM
  have hI0 : (0 : ℚ) ≤ M₀.card + M₁.card := by positivity
  set I : ℚ := M₀.card + M₁.card with hId
  have c0 : ∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 0 : ℚ) + ∑ Y ∈ O, (cn N L M₀ M₁ P₀ Y 0 : ℚ) ≤ 1 := by
    rw [← sum_union hdis]
    exact_mod_cast (sum_le_sum_of_subset (subset_univ _)).trans ((sum_cn N 0).le.trans gc0)
  have j0 : ∀ Y, (cn N L M₀ M₁ P₀ Y 1 : ℚ) = 0 := fun Y => by
    have := cn1 H N Y; exact_mod_cast (by omega : cn N L M₀ M₁ P₀ Y 1 = 0)
  have hCe : (HardCase.cC N B S : ℚ) = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
    have h2 : HardCase.cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
      simp only [HardCase.cC, cT]
      rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      split_ifs
      · rw [zero_add]
      · rw [sum_const_zero, add_zero]
    rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
  have h3 : (HardCase.cC N B S : ℚ) ≤ 2 * ∑ Y ∈ S, x Y + (∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 0 : ℚ)) * (2 * m - I / 2) := by
    rw [hCe, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun Y hY => ?_
    have := ((hx Y (hSB hY)).one (hS Y hY)).2
    rw [j0, zero_mul, add_zero] at this
    exact this
  have h4' : (m : ℚ) * (HardCase.cC N B S : ℚ) ≤ (4 * m - I / 2) * ∑ Y ∈ S, x Y := by
    rw [hCe, mul_sum, mul_sum]
    exact sum_le_sum fun Y hY => (hx Y (hSB hY)).one4 (hS Y hY)
  have h4 : (HardCase.cC N B S : ℚ) ≤ 4 * ∑ Y ∈ S, x Y := by
    have := mul_nonneg hI0 hSs
    refine le_of_mul_le_mul_left (a := (m : ℚ)) ?_ (by linarith)
    linarith
  have h1' : (25 ≤ m ∧ (16 * m - 144 : ℚ) ≤ crs tr (psum N S)) ∨ ((m : ℚ) = 23 ∧ (403 / 2 : ℚ) ≤ crs tr (psum N S)) := by
    rcases m23 with e | e
    · right
      have h1 := H.cut 13 (psum N S) (by omega) (by omega) (by omega) (by
        by_contra h; exact hout (Or.inr (Or.inl ⟨e, by omega⟩)))
      change _ ≤ 2 * crs tr (psum N S) + _ at h1
      have h3 : (13 * (2 * m) : ℚ) ≤ 2 * crs tr (psum N S) + 13 * (13 + 2) := by
        rw [hL] at h1; exact_mod_cast h1
      have e' : (m : ℚ) = 23 := by exact_mod_cast e
      refine ⟨e', ?_⟩
      rw [e'] at h3; linarith
    · left
      have h1 := H.cut 16 (psum N S) (by omega) (by omega) (by omega) (by
        by_contra h; exact hout (Or.inl ⟨e, by omega⟩))
      change _ ≤ 2 * crs tr (psum N S) + _ at h1
      have h3 : (16 * (2 * m) : ℚ) ≤ 2 * crs tr (psum N S) + 16 * (16 + 2) := by
        rw [hL] at h1; exact_mod_cast h1
      exact ⟨e, by linarith⟩
  have h2' : (crs tr (psum N S) : ℚ) ≤ I + 12 + (HardCase.cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) := by
    have : (crs tr (psum N S) : ℚ) ≤ I + 8 + 2 * L + (HardCase.cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) := by
      rw [hId]; exact_mod_cast h2
    have e : (L : ℚ) = 2 := by exact_mod_cast hL
    rw [e] at this; linarith
  have h7 : ∀ Z, sz N Z = 2 → ((∑ t, ct N Z t : ℕ) : ℚ) ≤ 4 * m - 8 +
      cn N L M₀ M₁ P₀ Z 0 * (2 * m - I / 2 + 4) := fun Z h => by
    have h1 := two_deg H N h
    rw [j0, ← hId] at h1
    linarith
  have h7' : ∀ Z, (cT N B Z : ℚ) ≤ (∑ t, ct N Z t : ℕ) := fun Z => by exact_mod_cast cT_le N B Z
  have k3 : ∀ Z, (cT N B Z + cF N B Z : ℚ) ≤ (∑ t, ct N Z t : ℕ) := fun Z => by
    exact_mod_cast cT_cF N B Z
  -- the cut around the block
  have hcutB : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → k ≤ (psum N B)ᶜ.card →
      (k * (2 * m) : ℚ) ≤ 2 * (I + 12 + (HardCase.cC N B S + ∑ Y ∈ O, (cF N B Y : ℚ))) + k * (k + 2) := by
    intro k hk1 hk2 hk3
    have k1 := H.cut k (psum N B) (by omega) (by omega) (by omega) hk3
    change _ ≤ 2 * crs tr (psum N B) + _ at k1
    have k1' : (k * (2 * m) : ℚ) ≤ 2 * crs tr (psum N B) + k * (k + 2) := by
      rw [hL] at k1; exact_mod_cast k1
    have k2 := cut_all H N hB' hSO
    have k2' : (crs tr (psum N B) : ℚ) ≤ I + 8 + 2 * L + (HardCase.cC N B S + ∑ Y ∈ O, (cF N B Y : ℚ)) := by
      rw [hId]; exact_mod_cast k2
    have e : (L : ℚ) = 2 := by exact_mod_cast hL
    rw [e] at k2'; linarith
  clear h2
  have hmB : ∀ Y ∈ B, cn N L M₀ M₁ P₀ Y 0 = 1 → pa N P₀ ∈ B := fun Y hY h => by
    rw [cn_part H N (by omega : cn N L M₀ M₁ P₀ Y 0 ≠ 0)]; exact hY
  have csB : ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 = 0 ∨ pa N P₀ ∈ B := by
    by_cases h : ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 = 0
    · exact Or.inl h
    · obtain ⟨Y, hY, h'⟩ := exists_ne_zero_of_sum_ne_zero h
      right; rw [cn_part H N h']; exact hSB hY
  have csq : ((∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 : ℕ) : ℚ) = ∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 0 : ℚ) := by push_cast; rfl
  set s := ∑ Y ∈ S, x Y
  have cS0 : (0 : ℚ) ≤ ∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 0 : ℚ) := by positivity
  set cs := ∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 0 : ℚ)
  have hE0 : (0 : ℚ) ≤ 2 * m - I / 2 := by linarith
  have hCs : (HardCase.cC N B S : ℚ) ≤ 2 * s + (2 * m - I / 2) := by
    have := mul_le_mul_of_nonneg_right (show cs ≤ 1 by
      have : (0 : ℚ) ≤ ∑ Y ∈ O, (cn N L M₀ M₁ P₀ Y 0 : ℚ) := by positivity
      linarith) hE0
    linarith
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
  · rw [card_eq_zero.1 h0, sum_empty] at h2'
    rw [card_eq_zero.1 h0, sum_empty]
    rcases h1' with ⟨_, h⟩ | ⟨e, h⟩
    · linarith
    · rw [e] at h4'; linarith
  · obtain ⟨Z, rfl⟩ := card_eq_one.1 h0
    have hcZ : (psum N {Z}).card = (pts N Z).card := by rw [card_psum, sum_singleton]
    rw [sum_singleton] at h2' c0 ⊢
    simp only [sum_singleton] at hcutB
    rcases h23 Z (by simp) with h | h
    · have l2 := h7 Z h
      have l3 := h7' Z
      have l5 := k3 Z
      have l6 := pts_sz H N Z
      rw [h] at l6
      rcases cn01 Z with q | q
      · have l1 := (hx Z (hOB (by simp))).two h q
        rw [q] at l2 l6; simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at l2
        rcases h1' with ⟨_, g⟩ | ⟨e, g⟩
        · linarith
        · have e' : m = 23 := by exact_mod_cast e
          have l7 := hcutB 9 (by omega) (by omega) (by
            by_contra h; exact hout (Or.inr (Or.inl ⟨e', by omega⟩)))
          push_cast at l7
          rw [e] at h4'; linarith
      · have l1 := (hx Z (hOB (by simp))).twoC h q
        rw [q] at l2 l6; simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at l2
        have cs1 : cs = 0 := by rw [q] at c0; push_cast at c0; linarith
        rw [cs1, zero_mul, add_zero] at h3
        rcases h1' with ⟨_, g⟩ | ⟨e, g⟩
        · linarith
        · have e' : m = 23 := by exact_mod_cast e
          have l7 := hcutB 7 (by omega) (by omega) (by
            by_contra h; exact hout (Or.inr (Or.inl ⟨e', by omega⟩)))
          push_cast at l7
          rw [e] at h4'; linarith
    · have l1 := three Z (by simp) h
      have l1' := (hx Z (hOB (by simp))).three' h
      rcases h1' with ⟨g0, g⟩ | ⟨e, g⟩
      · have : (25 : ℚ) ≤ m := by exact_mod_cast g0
        linarith
      · by_cases hs23 : 23 ≤ s
        · linarith
        · have l4 := mul_nonneg (show (0 : ℚ) ≤ 23 - s by linarith) (show (0 : ℚ) ≤ 40 - I by rw [e] at hI; linarith)
          rw [e] at h4'; linarith
  · obtain ⟨Z, Z', hne, e, hZ⟩ := hpair h0
    have hse : ∀ f : N.P → ℚ, ∑ Y ∈ O, f Y = f Z + f Z' := fun f => by rw [e, sum_pair hne]
    have hcZ : (psum N O).card = (pts N Z).card + (pts N Z').card := by rw [card_psum, e, sum_pair hne]
    have hOn : ∑ Z ∈ O, (sz N Z + cn N L M₀ M₁ P₀ Z 0) =
        (sz N Z + cn N L M₀ M₁ P₀ Z 0) + (sz N Z' + cn N L M₀ M₁ P₀ Z' 0) := by rw [e, sum_pair hne]
    rw [hOn] at hout
    have ZO : Z ∈ O := by rw [e]; simp
    have ZO' : Z' ∈ O := by rw [e]; simp
    rw [hse] at h2' c0 ⊢
    simp only [hse] at hcutB
    have l2 := h7 Z hZ
    have l3 := h7' Z
    have l6 := pts_sz H N Z
    rw [hZ] at l6
    rcases h23 Z' ZO' with h | h
    · have l2' := h7 Z' h
      have l3' := h7' Z'
      have l6' := pts_sz H N Z'
      rw [h] at l6'
      have k4 := k3 Z
      have k5 := k3 Z'
      have l1 := hO6 Z ZO
      have l1' := hO6 Z' ZO'
      by_cases q : cn N L M₀ M₁ P₀ Z 0 + cn N L M₀ M₁ P₀ Z' 0 = 0
      · -- `C` is not in the two parts
        have q1 : cn N L M₀ M₁ P₀ Z 0 = 0 := by omega
        have q2 : cn N L M₀ M₁ P₀ Z' 0 = 0 := by omega
        rw [q1] at l2 l6; rw [q2] at l2' l6'; simp only [Nat.cast_zero, zero_mul, add_zero] at l2 l2'
        rcases h1' with ⟨g0, g⟩ | ⟨em, g⟩
        · have g0' : (25 : ℚ) ≤ m := by exact_mod_cast g0
          have l7 := hcutB 8 (by omega) (by omega) (by
            by_contra h; exact hout (Or.inl ⟨g0, by omega⟩))
          push_cast at l7
          linarith
        · have e' : m = 23 := by exact_mod_cast em
          by_cases hs9 : 9 ≤ s
          · linarith
          have l4 := mul_nonneg (show (0 : ℚ) ≤ 9 - s by linarith) (show (0 : ℚ) ≤ 40 - I by rw [em] at hI; linarith)
          rcases csB with q3 | q3
          · have cs1 : cs = 0 := by rw [← csq, q3]; rfl
            rw [cs1, zero_mul, add_zero] at h3
            have l7 := hcutB 6 (by omega) (by omega) (by
              by_contra h; exact hout (Or.inr (Or.inr (Or.inl ⟨e', by omega, by omega⟩))))
            push_cast at l7
            rw [em] at h4'; linarith
          · have l7 := hcutB 8 (by omega) (by omega) (by
              by_contra h; exact hout (Or.inr (Or.inr (Or.inr (Or.inl ⟨e', by omega, by omega, q3⟩)))))
            push_cast at l7
            rw [em] at h4'; linarith
      · -- `C` is in one of them
        have c0' : cn N L M₀ M₁ P₀ Z 0 + cn N L M₀ M₁ P₀ Z' 0 ≤ 1 := by
          have : (cn N L M₀ M₁ P₀ Z 0 + cn N L M₀ M₁ P₀ Z' 0 : ℚ) ≤ 1 := by linarith
          exact_mod_cast this
        have c1' : (cn N L M₀ M₁ P₀ Z 0 : ℚ) + cn N L M₀ M₁ P₀ Z' 0 = 1 := by
          exact_mod_cast (by omega : cn N L M₀ M₁ P₀ Z 0 + cn N L M₀ M₁ P₀ Z' 0 = 1)
        have hP : pa N P₀ ∈ B := by
          rcases cn01 Z with q1 | q1
          · exact hmB Z' (hOB ZO') (by omega)
          · exact hmB Z (hOB ZO) q1
        have hx2 : (2 * m - 9 / 2 : ℚ) ≤ x Z + x Z' := by
          rcases cn01 Z with q1 | q1
          · have := (hx Z' (hOB ZO')).twoC h (by omega)
            linarith
          · have := (hx Z (hOB ZO)).twoC hZ q1
            linarith
        have cs1 : cs = 0 := by linarith
        rw [cs1, zero_mul, add_zero] at h3
        have l8 : (((∑ t, ct N Z t : ℕ) : ℚ) + (∑ t, ct N Z' t : ℕ)) ≤ 2 * (4 * m - 8) + (2 * m - I / 2 + 4) := by
          have hz : ∀ u v y : ℚ, u + v = 1 → u * y + v * y = y := fun u v y h => by rw [← add_mul, h, one_mul]
          have := hz _ _ (2 * m - I / 2 + 4 : ℚ) c1'
          clear hout hcutB
          linarith only [l2, l2', this]
        rcases h1' with ⟨g0, g⟩ | ⟨em, g⟩
        · have g0' : (25 : ℚ) ≤ m := by exact_mod_cast g0
          have l7 := hcutB 6 (by omega) (by omega) (by
            by_contra h; exact hout (Or.inl ⟨g0, by omega⟩))
          push_cast at l7
          linarith
        · have e' : m = 23 := by exact_mod_cast em
          have l7 := hcutB 7 (by omega) (by omega) (by
            by_contra hh; exact hout (Or.inr (Or.inr (Or.inr (Or.inr ⟨e', by omega, by omega, hP, by omega⟩)))))
          push_cast at l7
          rw [em] at h4'; linarith
    · have l2' := three Z' ZO' h
      have t0 := hT0 Z'
      rcases cn01 Z with q | q
      · have l1 := (hx Z (hOB ZO)).two hZ q
        rw [q] at l2; simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at l2
        rcases h1' with ⟨g0, g⟩ | ⟨em, g⟩
        · have g0' : (25 : ℚ) ≤ m := by exact_mod_cast g0
          linarith
        · rw [em] at h4'; linarith
      · have l1 := (hx Z (hOB ZO)).twoC hZ q
        linarith

end

end ReflMini
