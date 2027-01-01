import ReflTiny.Share

/-! Lines between a set of points and its complement, and the lines of a block at single bags. -/

namespace ReflTiny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open ReflFine hiding Sy hh ff al Sh
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

/-- the size of a set of points from which the cut bound is used -/
def kk (m L : ℕ) : ℕ := if L = 2 then (m - 11) / 2 else if L = 4 then (if m ≤ 58 then 19 else (m - 25) / 2) else (m - 46) / 2

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) (N : Normal (ta tr bag))
include H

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
lemma nU : (univ.filter fun t => ¬ Us tr bag t).card ≤ M₀.card + M₁.card + 8 + 2 * L := by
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
    crs tr (univ.filter fun p => pa N p ∈ S) ≤ M₀.card + M₁.card + 8 + 2 * L + (HardCase.cC N B S + ∑ Y ∈ O, cT N B Y) := by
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

/-- The lines at `p` with both other points in `X`. -/
lemma both_le (X : Finset P) (p : P) :
    ((At tr p).filter fun t => ∀ q ∈ tr t, q ≠ p → q ∈ X).card ≤ (X.erase p).card := by
  set F := (At tr p).filter fun t => ∀ q ∈ tr t, q ≠ p → q ∈ X
  have h1 : ∑ t ∈ F, ((tr t).erase p).card = F.card * 2 := by
    rw [sum_congr rfl fun t ht => show ((tr t).erase p).card = 2 by
      rw [card_erase_of_mem (mem_At.1 (mem_filter.1 ht).1), H.card3], sum_const, smul_eq_mul]
  have h2 : ∑ t ∈ F, ((tr t).erase p).card ≤ ∑ q ∈ X.erase p, (F.filter fun t => q ∈ tr t).card := by
    have : ∀ t ∈ F, ((tr t).erase p).card ≤ ∑ q ∈ X.erase p, if q ∈ tr t then 1 else 0 := by
      intro t ht
      rw [← card_filter]
      refine card_le_card fun q hq => ?_
      obtain ⟨h1, h2⟩ := mem_erase.1 hq
      exact mem_filter.2 ⟨mem_erase.2 ⟨h1, (mem_filter.1 ht).2 q h2 h1⟩, h2⟩
    refine (sum_le_sum this).trans ?_
    rw [sum_comm]
    exact sum_le_sum fun q _ => by rw [card_filter]
  have h3 : ∑ q ∈ X.erase p, (F.filter fun t => q ∈ tr t).card ≤ (X.erase p).card * 2 := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    refine (card_le_card fun t ht => ?_).trans (H.two p q (ne_of_mem_erase hq).symm)
    obtain ⟨h4, h5⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, mem_At.1 (mem_filter.1 h4).1, h5⟩
  omega

/-- The lines at a point off `C` that are not usable. -/
lemma un_off {p : P} (h : p ∉ C) : 2 * un tr bag p ≤ m + 3 * L + 2 + if L = 2 then 0 else 4 := by
  have h1 := mates_le H p
  have h3 := H.ov p
  have hJ := H.cJ
  have hc : (fb bag (bag p)).card ≤ 2 + if L = 2 then 0 else 1 := by
    rcases H.ty (bag p) with e | h' | h' | h' | h'
    · refine absurd ?_ h
      rw [← H.fC]; exact mem_fb.2 e
    · rw [h'.card.1]
      obtain ⟨y, x, x', y0, y1, -⟩ := h'
      have : 0 < (M₀ ∩ M₁).card := card_pos.2 ⟨y, mem_inter.2 ⟨y0, y1⟩⟩
      rw [if_neg (by omega)]
    · rw [h'.card.1]; omega
    · rw [h'.card.1]; omega
    · rw [h'.card]; omega
  rw [un_eq p H.card3]
  split_ifs at hc ⊢ <;> omega

lemma un_far {p : P} (h : p = P₀ ∨ p ∉ C) : 2 * un tr bag p ≤ m + 4 * L + 1 ∨
    2 * un tr bag p ≤ m + 3 * L + 2 + if L = 2 then 0 else 4 := by
  rcases h with rfl | h
  · left
    have := H.pole₀; have := H.cM; have := H.C4; have := H.eM
    omega
  · exact Or.inr (un_off H h)

/-- Not almost all points are in the single bags of a block. -/
lemma not_all_old (h58 : ¬ (L = 4 ∧ m ≤ 58)) {B S : Finset N.P} (hB : B ∈ N.𝓑) (hSB : S ⊆ B) (hS : ∀ Y ∈ S, sz N Y = 1) :
    kk m L ≤ (univ.filter fun p => pa N p ∈ S)ᶜ.card := by
  by_contra hc
  push Not at hc
  set A := univ.filter fun p => pa N p ∈ S with hA
  have hnA : ∀ {p}, p ∉ A → pa N p ∉ S := fun {p} h h' => h (mem_filter.2 ⟨mem_univ _, h'⟩)
  have h5 : ∀ (t : T) (hu : Us tr bag t), ∀ r ∈ tr t, pa N r ∈ im N (⟨t, hu⟩ : TU tr bag) := fun t hu r hr => by
    rw [im_eq]; exact mem_image_of_mem _ hr
  have hin : ∀ {t : T} (_ : Us tr bag t) {p q q' : P}, p ∈ tr t → q ∈ tr t → q' ∈ tr t → q ≠ q' → pa N p ∉ B →
      pa N q ∈ S → pa N q' ∉ B := by
    intro t hu p q q' hp hq hq' hne hpB hqS hqB
    have h6 : pa N q ≠ pa N q' := fun h => hne (hu q hq q' hq' (sz_one_inj N (hS _ hqS) h.symm).symm)
    exact hpB (two_in N hB (h5 t hu q hq) (h5 t hu q' hq') h6 (hSB hqS) hqB (h5 t hu p hp))
  -- a point whose part is not in the block
  have main : ∀ w, pa N w ∉ B → (w = P₀ ∨ w ∉ C ∧ pa N P₀ ∈ B) → False := by
    intro w hw hwC
    have uw := un_far H (hwC.imp id fun h => h.1)
    have hwA : w ∈ Aᶜ := by
      rw [mem_compl]; exact fun h => hw (hSB (mem_filter.1 h).2)
    have hco := card_erase_add_one hwA
    have hok := H.ok
    by_cases hl : ∃ t, w ∈ tr t ∧ Us tr bag t ∧ ∃ w' ∈ tr t, w' ≠ w ∧ pa N w' ∉ B
    · obtain ⟨t, hwt, hu, w', hw', hne, hwB'⟩ := hl
      have hCw : w' ∉ C := by
        intro h
        have h1 : bag w' = bag P₀ := by rw [← H.fC] at h; exact mem_fb.1 h
        rcases hwC with rfl | h2
        · exact hne (hu w' hw' w hwt h1)
        · exact hwB' (by rw [pa, h1]; exact h2.2)
      have uw' := un_off H hCw
      have hlow : ∀ w, pa N w ∉ B → m ≤ un tr bag w + lnk tr Aᶜ w := by
        intro w hw
        rw [← H.deg w, un, lnk]
        refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
        by_cases hu : Us tr bag t
        · refine mem_union_right _ (mem_filter.2 ⟨ht, ?_⟩)
          have hwt := mem_At.1 ht
          have h4 : 1 < ((tr t).erase w).card := by rw [card_erase_of_mem hwt, H.card3]; omega
          obtain ⟨q, hq, q', hq', hne⟩ := one_lt_card.1 h4
          obtain ⟨hq1, hq2⟩ := mem_erase.1 hq
          obtain ⟨hq1', hq2'⟩ := mem_erase.1 hq'
          by_cases hqA : q ∈ A
          · refine ⟨q', hq2', hq1', ?_⟩
            rw [mem_compl]
            intro h
            exact hin hu hwt hq2 hq2' hne hw (mem_filter.1 hqA).2 (hSB (mem_filter.1 h).2)
          · exact ⟨q, hq2, hq1, mem_compl.2 hqA⟩
        · exact mem_union_left _ (mem_filter.2 ⟨ht, hu⟩)
      have h1 := hlow w hw
      have h2 := hlow w' hwB'
      have h3 := H.pr₂ w w' t hwt hw' hne.symm Aᶜ
      unfold kk at hc
      rcases hok with ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩
      · norm_num at * <;> omega
      · rw [if_neg (by norm_num), if_pos rfl, if_neg (by omega)] at hc
        norm_num at * <;> omega
      · norm_num at * <;> omega
      · exact h58 ⟨rfl, m2⟩
    · push Not at hl
      have h1 : m ≤ un tr bag w + ((At tr w).filter fun t => ∀ q ∈ tr t, q ≠ w → q ∈ Aᶜ).card := by
        rw [← H.deg w, un]
        refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
        by_cases hu : Us tr bag t
        · refine mem_union_right _ (mem_filter.2 ⟨ht, fun q hq hqw => ?_⟩)
          have hwt := mem_At.1 ht
          rw [mem_compl]
          intro hqA
          have h4 : 0 < (((tr t).erase w).erase q).card := by
            rw [card_erase_of_mem (mem_erase.2 ⟨hqw, hq⟩), card_erase_of_mem hwt, H.card3]; omega
          obtain ⟨q', hq'⟩ := card_pos.1 h4
          obtain ⟨n1, hq'⟩ := mem_erase.1 hq'
          obtain ⟨n2, hq'⟩ := mem_erase.1 hq'
          exact hin hu hwt hq hq' (Ne.symm n1) hw (mem_filter.1 hqA).2 (hl t hwt hu q' hq' n2)
        · exact mem_union_left _ (mem_filter.2 ⟨ht, hu⟩)
      have h2 := both_le H Aᶜ w
      unfold kk at hc
      rcases hok with ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩
      · norm_num at * <;> omega
      · rw [if_neg (by norm_num), if_pos rfl, if_neg (by omega)] at hc
        norm_num at * <;> omega
      · norm_num at * <;> omega
      · exact h58 ⟨rfl, m2⟩
  have hall : ∀ Y : N.P, Y ∈ B := by
    intro Y
    by_contra hY
    by_cases h0 : pa N P₀ ∈ B
    · obtain ⟨v, rfl⟩ := N.surj Y
      obtain ⟨p, hp⟩ := card_pos.1 (fb_card H v).2
      have hpv := mem_fb.1 hp
      refine main p (by rw [pa, hpv]; exact hY) (Or.inr ⟨fun h => hY ?_, h0⟩)
      rw [← H.fC] at h
      rw [← hpv, mem_fb.1 h]; exact h0
    · exact main P₀ h0 (Or.inl rfl)
  have h1 : Fintype.card N.P ≤ B.card := card_le_card fun Y _ => hall Y
  have h2 : Fintype.card N.P ≤ Fintype.card V := Fintype.card_le_of_surjective _ N.surj
  have h3 : wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
    single_le_sum (f := fun B : Finset N.P => wt B.card) (fun _ _ => Nat.zero_le _) hB
  have h4 := N.count
  have h5 : B.card ≤ wt B.card + 2 := by unfold wt; omega
  omega

/-- The degree of a part with two bags. -/
lemma two_deg {Y : N.P} (h : sz N Y = 2) : ((∑ t, ct N Y t : ℕ) : ℚ) ≤ 4 * m - 8 +
    cn N L M₀ M₁ P₀ Y 0 * (2 * m - (M₀.card + M₁.card) / 2 + 4) + cn N L M₀ M₁ P₀ Y 1 * m := by
  have hm : (41 : ℚ) ≤ m := (nine H).1
  rw [ct_sum H, sum_pts N Y]
  have pos : ∀ p, (0 : ℚ) ≤ un tr bag p := fun p => by positivity
  have h1 := sum_ki_le (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀) N Y
    (fun v => ∑ p ∈ fb bag v, (m - un tr bag p : ℚ))
    ![4 * m - (M₀.card + M₁.card) / 2, 3 * m - 4, 2 * m - 4, 2 * m - 4, 2 * m - 4] (by
    intro v _
    rcases H.kind v with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
      simp only [Matrix.cons_val]
    · have h1 : P₁ ∈ C.erase P₀ := mem_erase.2 ⟨H.h01.symm, H.h1⟩
      rw [h, ← add_sum_erase _ _ H.h0, ← add_sum_erase _ _ h1]
      have h2 : ∑ p ∈ (C.erase P₀).erase P₁, (m - un tr bag p : ℚ) ≤ ((C.erase P₀).erase P₁).card * m := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun p _ => by have := pos p; linarith
      have c1 := card_erase_add_one H.h0
      have c2 := card_erase_add_one h1
      have c3 : (((C.erase P₀).erase P₁).card : ℚ) ≤ 2 := by
        have := H.C4; exact_mod_cast (by omega : ((C.erase P₀).erase P₁).card ≤ 2)
      have h3 := mul_le_mul_of_nonneg_right c3 (show (0 : ℚ) ≤ m by positivity)
      have h7 : (M₀.card + M₁.card : ℚ) ≤ 2 * (un tr bag P₀ + un tr bag P₁) := by exact_mod_cast H.pole'
      linarith
    · obtain ⟨y, x, x', y0, y1, a1, a2, b1, b2, e⟩ := h
      have n1 : y ≠ x := fun h => a2 (h ▸ y1)
      have n2 : y ≠ x' := fun h => b2 (h ▸ y0)
      have n3 : x ≠ x' := fun h => a2 (h ▸ b1)
      rw [e, sum_insert (by simp [n1, n2]), sum_pair n3]
      have h1 := two_un H (mem_union_left _ a1) (fun h => a2 (mem_inter.1 h).2)
      have h2 := two_un H (mem_union_right _ b1) (fun h => b2 (mem_inter.1 h).1)
      have := pos y
      linarith
    · obtain ⟨x, x', hne, a1, a2, b1, b2, e, -⟩ := h
      rw [e, sum_pair hne]
      have h1 := two_un H (mem_union_left _ a1) (fun h => a2 (mem_inter.1 h).2)
      have h2 := two_un H (mem_union_left _ b1) (fun h => b2 (mem_inter.1 h).2)
      linarith
    · obtain ⟨x, x', hne, a1, a2, b1, b2, e, -⟩ := h
      rw [e, sum_pair hne]
      have h1 := two_un H (mem_union_right _ a1) (fun h => a2 (mem_inter.1 h).1)
      have h2 := two_un H (mem_union_right _ b1) (fun h => b2 (mem_inter.1 h).1)
      linarith
    · obtain ⟨x, -, -, e⟩ := h
      rw [e, sum_singleton]
      have := pos x
      linarith)
  have h2 := sz_eq H N Y
  rw [h, Fin.sum_univ_five] at h2
  have h3 : (2 : ℚ) = cn N L M₀ M₁ P₀ Y 0 + cn N L M₀ M₁ P₀ Y 1 + cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3 +
      cn N L M₀ M₁ P₀ Y 4 := by exact_mod_cast h2
  rw [Fin.sum_univ_five] at h1
  simp only [Matrix.cons_val] at h1
  have h4 := congrArg (fun x : ℚ => x * (2 * m - 4)) h3
  beta_reduce at h4
  linarith

/-- The block lines at a single bag, by the lines at its points to a small set. Here `e` bounds the points of a part with two bags, if there are two
parts with more than one bag. -/
lemma T_pts {B S O : Finset N.P} (hSO : S ∪ O = B) {e : ℕ}
    (hO : O.card ≤ 1 ∨ ∃ Z ∈ O, O.card = 2 ∧ (pts N Z).card ≤ e)
    {Y : N.P} (hYS : Y ∈ S) :
    ∃ X : Finset P, X.card + (pts N Y).card ≤ (univ.filter fun p => pa N p ∈ S).card + e ∧
      cT N B Y ≤ ∑ p ∈ pts N Y, lnk tr X p := by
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
  exact ⟨_, by omega, h1⟩

end

end ReflTiny
