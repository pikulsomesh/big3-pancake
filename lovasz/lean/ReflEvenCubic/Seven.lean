import ReflCubic.Sys4

/-! There are not exactly `3m - 12` points, if two neighbours have at most four common neighbours, and there are seven points that are
related to a given point `y` by two triangles with a common edge. -/

namespace ReflEvenCubic

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap ReflCubic
open Classical

variable {P T : Type u} [Fintype P] [Fintype T] {tr : T → Finset P} {m : ℕ}

lemma nbs_symm {p q : P} (h : q ∈ nbs tr p) : p ∈ nbs tr q := by
  obtain ⟨h1, t, h2, h3⟩ := mem_nbs.1 h
  exact mem_nbs.2 ⟨h1.symm, t, h3, h2⟩

theorem no_seven (H : Map tr m) (hm : 22 ≤ m) (h4 : ∀ p q, q ∈ nbs tr p → (nbs tr p ∩ nbs tr q).card ≤ 4)
    (hv : Fintype.card P + 12 = 3 * m) (y : P) (Z : Finset P) (hZ : 7 ≤ Z.card) (hy : y ∉ Z)
    (hz : ∀ z ∈ Z, ∃ p q, q ∈ nbs tr p ∧ p ∈ nbs tr y ∧ q ∈ nbs tr y ∧ p ∈ nbs tr z ∧ q ∈ nbs tr z) : False := by
  -- the third point has few neighbours in the two other sets
  have small : ∀ p q w, p ∈ nbs tr w → q ∈ nbs tr w → ((nbs tr p ∪ nbs tr q) ∩ nbs tr w).card ≤ 8 := by
    intro p q w h1 h2
    rw [union_inter_distrib_right]
    have a1 := h4 p w (nbs_symm h1)
    have a2 := h4 q w (nbs_symm h2)
    have := card_union_le (nbs tr p ∩ nbs tr w) (nbs tr q ∩ nbs tr w)
    omega
  have cnt : ∀ p q w, q ∈ nbs tr p → p ∈ nbs tr w → q ∈ nbs tr w →
      (nbs tr p ∪ nbs tr q) ∪ nbs tr w = univ ∧ (nbs tr p ∩ nbs tr q).card = 4 := by
    intro p q w h1 h2 h3
    have a1 := card_union_add_card_inter (nbs tr p) (nbs tr q)
    have a2 := card_union_add_card_inter (nbs tr p ∪ nbs tr q) (nbs tr w)
    have a3 := small p q w h2 h3
    have a4 := h4 p q h1
    have a5 := card_le_univ ((nbs tr p ∪ nbs tr q) ∪ nbs tr w)
    rw [H.card_nbs, H.card_nbs] at a1
    rw [H.card_nbs] at a2
    refine ⟨?_, by omega⟩
    rw [← card_eq_iff_eq_univ]
    omega
  have on : ∀ {t p q}, p ∈ tr t → q ∈ tr t → q ≠ p → q ∈ nbs tr p := fun h1 h2 h3 => mem_nbs.2 ⟨h3, _, h1, h2⟩
  -- two neighbours have four common neighbours
  have four : ∀ p q, q ∈ nbs tr p → (nbs tr p ∩ nbs tr q).card = 4 := by
    intro p q h
    obtain ⟨h1, t, h2, h3⟩ := mem_nbs.1 h
    obtain ⟨w, w1, w2, e⟩ := H.third t h2 h3 h1.symm
    have hw : w ∈ tr t := by rw [e]; simp
    exact (cnt p q w h (on hw h2 w1.symm) (on hw h3 w2.symm)).2
  -- other points have at least `m / 2`
  have half : ∀ w, w ∉ nbs tr y → m ≤ 2 * (nbs tr w ∩ nbs tr y).card := by
    intro w hw
    rw [← H.sum_nbs w _ hw]
    refine le_trans (le_of_eq ?_) (card_nsmul_le_sum (At tr w) _ 1 fun t ht => ?_)
    · rw [smul_eq_mul, mul_one, H.deg]
    have ht := mem_At.1 ht
    obtain ⟨u, hu, huw⟩ := exists_mem_ne (by rw [H.card3]; norm_num : 1 < (tr t).card) w
    obtain ⟨u', w1, w2, e⟩ := H.third t ht hu huw.symm
    have hu' : u' ∈ tr t := by rw [e]; simp
    have h1 := (cnt w u u' (on ht hu huw) (on hu' ht w1.symm) (on hu' hu w2.symm)).1
    have h2 : y ∈ (nbs tr w ∪ nbs tr u) ∪ nbs tr u' := by rw [h1]; exact mem_univ _
    rcases mem_union.1 h2 with h2 | h2
    · rcases mem_union.1 h2 with h2 | h2
      · exact absurd (nbs_symm h2) hw
      · exact card_pos.2 ⟨u, mem_inter.2 ⟨hu, nbs_symm h2⟩⟩
    · exact card_pos.2 ⟨u', mem_inter.2 ⟨hu', nbs_symm h2⟩⟩
  -- the points of `Z` have almost all
  have big : ∀ z ∈ Z, m ≤ (nbs tr z ∩ nbs tr y).card + 6 := by
    intro z hzZ
    obtain ⟨p, q, h1, h2, h3, h5, h6⟩ := hz z hzZ
    have a1 := (cnt p q y h1 h2 h3).1
    have a2 := (cnt p q z h1 h5 h6).1
    have a3 := small p q y h2 h3
    have a4 : nbs tr y \ (nbs tr p ∪ nbs tr q) ∪ {p, q} ⊆ nbs tr z ∩ nbs tr y := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨k1, k2⟩ := mem_sdiff.1 hx
        have : x ∈ (nbs tr p ∪ nbs tr q) ∪ nbs tr z := by rw [a2]; exact mem_univ _
        exact mem_inter.2 ⟨(mem_union.1 this).resolve_left k2, k1⟩
      · simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [mem_inter.2 ⟨h5, h2⟩, mem_inter.2 ⟨h6, h3⟩]
    have a5 := card_le_card a4
    have a6 := card_sdiff_add_card_inter (nbs tr y) (nbs tr p ∪ nbs tr q)
    rw [H.card_nbs, inter_comm] at a6
    rw [card_union_of_disjoint, card_pair (mem_nbs.1 h1).1.symm] at a5
    · omega
    · rw [disjoint_left]
      intro x hx hx'
      refine (mem_sdiff.1 hx).2 ?_
      simp only [mem_insert, mem_singleton] at hx'
      rcases hx' with rfl | rfl
      exacts [mem_union_right _ (nbs_symm h1), mem_union_left _ h1]
  -- the sum
  have tot : ∑ w, (nbs tr w ∩ nbs tr y).card = m * m := by
    have h1 : ∀ w, (nbs tr w ∩ nbs tr y).card = ∑ u ∈ nbs tr y, if w ∈ nbs tr u then 1 else 0 := fun w => by
      rw [← card_filter]
      congr 1
      ext u
      rw [mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.2, nbs_symm h.1⟩, fun h => ⟨nbs_symm h.2, h.1⟩⟩
    simp only [h1]
    rw [sum_comm]
    have h2 : ∀ u ∈ nbs tr y, (∑ w, if w ∈ nbs tr u then 1 else 0) = m := fun u _ => by
      rw [← H.card_nbs u, card_eq_sum_ones, ← sum_filter]; congr 1; ext; simp
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, H.card_nbs]
  have hyy : y ∉ nbs tr y := by simp [nbs]
  have low : ∀ w, m + ((if w = y then m else 0) + if w ∈ Z then m - 12 else 0) ≤
      2 * (nbs tr w ∩ nbs tr y).card + if w ∈ nbs tr y then m - 8 else 0 := by
    intro w
    by_cases h1 : w = y
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right hy, ite_eq_right hyy, inter_self, H.card_nbs]; omega
    rw [ite_eq_right h1]
    by_cases h2 : w ∈ Z
    · have := big w h2
      have h3 : w ∉ nbs tr y := fun h => by
        have := h4 w y (nbs_symm h); omega
      rw [ite_eq_left h2, ite_eq_right h3]; omega
    rw [ite_eq_right h2]
    by_cases h3 : w ∈ nbs tr y
    · rw [ite_eq_left h3, four w y (nbs_symm h3)]; omega
    · rw [ite_eq_right h3]; have := half w h3; omega
  have h5 := sum_le_sum fun w (_ : w ∈ univ) => low w
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, tot, sum_const, card_univ, smul_eq_mul,
    sum_ite_eq' univ y, ite_eq_left (mem_univ y), ← sum_filter, sum_const, ← sum_filter, sum_const, smul_eq_mul,
    smul_eq_mul, filter_mem_eq_inter, univ_inter, filter_mem_eq_inter, univ_inter, H.card_nbs] at h5
  have h6 : 7 * (m - 12) ≤ Z.card * (m - 12) := Nat.mul_le_mul_right _ hZ
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h7 : Fintype.card P = 54 + 3 * x := by omega
  rw [h7] at h5
  rw [show 22 + x - 12 = 10 + x by omega] at h5 h6
  rw [show 22 + x - 8 = 14 + x by omega] at h5
  nlinarith

end ReflEvenCubic
