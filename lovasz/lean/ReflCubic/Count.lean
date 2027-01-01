import ReflCubic.Light

/-! The count: there is no normal form, so there is a tree of lines on the bags. -/

namespace ReflCubic

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap
open ReflFine (fb mem_fb)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C : Finset P} {m : ℕ}

/-- **Blocks that contain every pair of parts.** -/
lemma exists_lin (tcard : ∀ t, (tr t).card = 3) (N : Normal (ta tr bag)) : ∃ 𝓒 : Finset (Finset N.P), Lin tr (pa N) 𝓒 ∧
    Fintype.card V + 3 + ∑ B ∈ 𝓒, wt B.card ≤ 2 * Fintype.card N.P := by
  set 𝓔 : Finset (Finset N.P) := univ.filter fun E => E.card = 2 ∧ ¬ ∃ B ∈ N.𝓑, E ⊆ B with h𝓔
  have hE : ∀ {E}, E ∈ 𝓔 ↔ E.card = 2 ∧ ¬ ∃ B ∈ N.𝓑, E ⊆ B := fun {E} => by simp [h𝓔]
  have two : ∀ {X Y : N.P} {B B' : Finset N.P}, X ≠ Y → X ∈ B → Y ∈ B → X ∈ B' → Y ∈ B' → 2 ≤ (B ∩ B').card := by
    intro X Y B B' h h1 h2 h3 h4
    rw [← card_pair h]
    refine card_le_card fun z hz => ?_
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [mem_inter.2 ⟨h1, h3⟩, mem_inter.2 ⟨h2, h4⟩]
  have pr : ∀ {X Y : N.P} {E : Finset N.P}, X ≠ Y → X ∈ E → Y ∈ E → E.card = 2 → E = {X, Y} := by
    intro X Y E h h1 h2 h3
    refine (eq_of_subset_of_card_le (fun z hz => ?_) (by rw [h3, card_pair h])).symm
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have sub : ∀ {X Y : N.P} {B : Finset N.P}, X ∈ B → Y ∈ B → ({X, Y} : Finset N.P) ⊆ B := by
    intro X Y B h1 h2 z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have inter : ∀ B ∈ N.𝓑 ∪ 𝓔, ∀ B' ∈ N.𝓑 ∪ 𝓔, ∀ X Y, X ≠ Y → X ∈ B → Y ∈ B → X ∈ B' → Y ∈ B' → B = B' := by
    intro B hB B' hB' X Y h h1 h2 h3 h4
    rcases mem_union.1 hB with hB | hB <;> rcases mem_union.1 hB' with hB' | hB'
    · by_contra hne
      exact absurd ((two h h1 h2 h3 h4).trans (N.inter B hB B' hB' hne)) (by norm_num)
    · obtain ⟨e1, e2⟩ := hE.1 hB'
      exact absurd ⟨B, hB, by rw [pr h h3 h4 e1]; exact sub h1 h2⟩ e2
    · obtain ⟨e1, e2⟩ := hE.1 hB
      exact absurd ⟨B', hB', by rw [pr h h1 h2 e1]; exact sub h3 h4⟩ e2
    · rw [pr h h1 h2 (hE.1 hB).1, pr h h3 h4 (hE.1 hB').1]
  refine ⟨N.𝓑 ∪ 𝓔, ⟨?_, ?_, inter, ?_⟩, ?_⟩
  · intro B hB
    rcases mem_union.1 hB with h | h
    exacts [N.two_le B h, (hE.1 h).1.ge]
  · intro X Y h
    by_cases h1 : ∃ B ∈ N.𝓑, ({X, Y} : Finset N.P) ⊆ B
    · obtain ⟨B, hB, h2⟩ := h1
      exact ⟨B, mem_union_left _ hB, h2 (by simp), h2 (by simp)⟩
    · exact ⟨{X, Y}, mem_union_right _ (hE.2 ⟨card_pair h, h1⟩), by simp, by simp⟩
  · intro t p hp q hq r hr h1 h2 B hB hpB hqB
    by_cases h3 : pa N q = pa N r
    · rw [← h3]; exact hqB
    have hu : Us tr bag t := by
      intro x hx y hy hxy
      by_contra hne
      -- three parts, so three bags
      have h4 : ({pa N p, pa N q, pa N r} : Finset N.P) ⊆ ((tr t).erase x).image (pa N) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        have : ∀ s ∈ tr t, pa N s ∈ ((tr t).erase x).image (pa N) := by
          intro s hs
          by_cases hsx : s = x
          · exact mem_image.2 ⟨y, mem_erase.2 ⟨fun h => hne h.symm, hy⟩, by rw [hsx, pa, pa, hxy]⟩
          · exact mem_image.2 ⟨s, mem_erase.2 ⟨hsx, hs⟩, rfl⟩
        rcases hz with rfl | rfl | rfl
        exacts [this p hp, this q hq, this r hr]
      have h5 := (card_le_card h4).trans card_image_le
      rw [card_erase_of_mem hx, card_insert_of_notMem (by simp [h1, h2]), card_pair h3] at h5
      rw [tcard] at h5
      omega
    have himg : ∀ s ∈ tr t, pa N s ∈ (ta tr bag ⟨t, hu⟩).image N.π := fun s hs =>
      mem_image.2 ⟨bag s, mem_image_of_mem _ hs, rfl⟩
    obtain ⟨B', hB', h4⟩ := N.cover ⟨t, hu⟩ (by
      rw [← card_pair h1]
      exact card_le_card (sub (himg p hp) (himg q hq)))
    have := inter B hB B' (mem_union_left _ hB') _ _ h1 hpB hqB (h4 (himg p hp)) (h4 (himg q hq))
    rw [this]; exact h4 (himg r hr)
  · have h1 : ∑ B ∈ N.𝓑 ∪ 𝓔, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card + ∑ B ∈ 𝓔, wt B.card := by
      rw [← sum_union_inter]; omega
    have h2 : ∑ B ∈ 𝓔, wt B.card = 0 := sum_eq_zero fun B hB => by rw [(hE.1 hB).1]; rfl
    have := N.count
    omega

end ReflCubic
