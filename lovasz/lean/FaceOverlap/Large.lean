import FaceOverlap.Special

/-! Theorem 5 of `lovasz/FACE_OVERLAP.md`: the count when only the weak form of (H2) holds, where a triple
may use `P` to cross. All points of `P` are in one part. -/

namespace FaceOverlap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open FaceAny (np μ K PY mem_PY UP mem_UP card_UP)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w n m l : ℚ} {P : Finset V}

/-- What replaces the strong cut condition. -/
structure Weak (τ : T → Finset V) (w n : ℚ) (P : Finset V) : Prop where
  /-- Two large sets that leave out at most two points have many common triples (Lemma C). -/
  two : ∀ X Y : Finset V, Disjoint X P → Disjoint Y P → Disjoint X Y → 2 * n ≤ 3 * X.card →
    2 * n ≤ 3 * Y.card → (X ∪ Y ∪ P)ᶜ.card ≤ 2 → n / 3 + 1 / 6 ≤ K τ w X Y + (X ∪ Y ∪ P)ᶜ.card
  /-- Four or more large sets have many crossing triples together. -/
  many : ∀ 𝒳 : Finset (Finset V), 4 ≤ 𝒳.card → (∀ X ∈ 𝒳, ∀ Y ∈ 𝒳, X ≠ Y → Disjoint X Y) →
    (∀ X ∈ 𝒳, Disjoint X P ∧ 2 * n ≤ 3 * X.card ∧ 2 * n ≤ 3 * (X ∪ P)ᶜ.card) →
    (𝒳.card - 2) * n < ∑ X ∈ 𝒳, K τ w X (X ∪ P)ᶜ

variable {N : Normal τ} {B : Finset N.P} (H : Sys τ w n m P)
include H

lemma pair_weak (hW : Weak τ w n P) {Y₀ Y : N.P} (hS : Sp N P = {Y₀}) (h0 : Y₀ ∈ B)
    (hY : (od N P B).erase Y₀ = {Y}) (hk : sz N Y = 2) (hs : 2 * n ≤ 3 * ((sg N P B).card : ℚ))
    (h : 2 * n + 12 ≤ 3 * ((RR N P B).card : ℚ)) : 2 ≤ CC N w P B + uu N w P B Y₀ := by
  have hn := H.hn
  have hYe : Y ∈ (od N P B).erase Y₀ := by rw [hY]; exact mem_singleton_self Y
  have hYB := mem_of_mem_erase hYe
  have hYs : Y ∉ Sp N P := fun h => by rw [hS, mem_singleton] at h; exact (mem_erase.1 hYe).1 h
  have hS1 : ∀ X ∈ ({Y} : Finset N.P), X ∉ Sp N P := by simpa using hYs
  have hS2 : ({Y} : Finset N.P) ⊆ od N P B := singleton_subset_iff.2 hYB
  have f1 := FF_le H (N := N) (B := B) (Y₀ := Y₀) (S := {Y})
  rw [hY, sdiff_self, bot_eq_empty, sum_empty, add_zero] at f1
  obtain ⟨r1, r2⟩ := RR_card hS2 hS1
  rw [sum_singleton, hk] at r2
  push_cast at r2
  have e1 : (AA N P B ∪ UP N {Y} ∪ P)ᶜ = RR N P B \ UP N {Y} := by
    ext x; simp only [RR, mem_compl, mem_union, mem_sdiff]; tauto
  have e2 : (AA N P B ∪ (RR N P B \ UP N {Y}) ∪ P)ᶜ ⊆ UP N {Y} := fun x hx => by
    simp only [RR, mem_compl, mem_union, mem_sdiff, not_or, not_and, not_not] at hx
    by_contra h
    exact h (hx.1.2 ⟨hx.1.1, hx.2⟩)
  have e3 := card_le_card e2
  rw [card_UP, sum_singleton, hk] at e3
  have h1 := hW.two (AA N P B) (RR N P B \ UP N {Y}) AA_P (disjoint_of_subset_left sdiff_subset RR_P)
    (disjoint_left.2 fun x hx h' => mem_compl.1 (mem_sdiff.1 h').1 (mem_union_left _ hx))
    (by rw [card_AA]; exact hs) (by rw [r2]; linarith) e3
  rw [e1] at f1
  have : (((AA N P B ∪ (RR N P B \ UP N {Y}) ∪ P)ᶜ.card : ℕ) : ℚ) ≤ 2 := by exact_mod_cast e3
  linarith

/-- **The count of Theorem 5.** -/
theorem no_normal_weak (hW : Weak τ w n P) {Y₀ : N.P} (hS : Sp N P = {Y₀}) : False := by
  have hn := H.hn
  have h1 := account H N (xx N w n 1 P) (fun Y => if Y ∈ Sp N P then n else 0) (fun Y hY => by
    by_cases h : Y ∈ Sp N P
    · simpa only [h, ite_true] using (special_one H N h).1
    · simpa only [h, ite_false, add_zero] using ordinary H N h hY)
    (fun Y hY => by rw [ite_eq_right ((mem_Fr N).1 hY).1])
  rw [hS] at h1
  simp only [mem_singleton, sum_ite_eq', mem_univ, ite_true] at h1
  suffices h : -(2 * n) < ∑ B ∈ big N, val N w n 1 P B by
    simp only [val] at h; linarith
  have key : ∀ B ∈ big N, 0 ≤ val N w n 1 P B ∨ ((RR N P B).card ≤ 4 ∧ -(2 * n) < val N w n 1 P B) ∨
      (Y₀ ∈ B ∧ 2 * n ≤ 3 * ((AA N P B).card : ℚ) ∧ 2 * n + 12 ≤ 3 * ((RR N P B).card : ℚ) ∧
        K τ w (AA N P B) (AA N P B ∪ P)ᶜ - n ≤ val N w n 1 P B) := fun B hB => by
    by_cases h : Y₀ ∈ B
    · rcases rowS_gen H hS hB h (fun Y hY hk => pair_weak H hW hS h hY hk) with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    · have hc : ∀ t, In3 N B t → np τ P t = 0 := fun t => clean_of fun Y hY => by
        rw [hS, mem_singleton] at hY; exact hY ▸ h
      rcases le_or_gt (RR N P B).card 4 with h4 | h4
      · exact Or.inr (Or.inl ⟨h4, val_all H zero_le_one (RR_pos H hB hc) h4⟩)
      · exact Or.inl (row H hB (by norm_num) hc (Or.inr h4))
  by_cases hQ : ∃ Q ∈ big N, (RR N P Q).card ≤ 4
  · -- one block has nearly all points as singles, no other one lacks anything
    obtain ⟨Q, hQ, h4⟩ := hQ
    have hoth : ∀ B ∈ (big N).erase Q, 0 ≤ val N w n 1 P B := fun B hB => by
      obtain ⟨hne, hB⟩ := mem_erase.1 hB
      rcases key B hB with h | h | ⟨-, h, -⟩
      · exact h
      · exact absurd (near_unique H hB hQ h.1 h4) hne
      exfalso
      have h3 : (AA N P B ∩ AA N P Q).card ≤ 1 := by
        rw [card_le_one]
        intro x hx y hy
        obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
        obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
        by_contra hxy
        exact hne (big_eq hB hQ (fun h => hxy (single_inj hx1 h)) (mem_filter.1 ((mem_UP N).1 hx1)).1
          (mem_filter.1 ((mem_UP N).1 hy1)).1 (mem_filter.1 ((mem_UP N).1 hx2)).1
          (mem_filter.1 ((mem_UP N).1 hy2)).1)
      have h5 : AA N P B ⊆ (AA N P B ∩ AA N P Q) ∪ RR N P Q := fun x hx => by
        have := disjoint_left.1 AA_P hx
        simp only [RR, mem_union, mem_inter, mem_compl, not_or]; tauto
      have h6 := (card_le_card h5).trans (card_union_le _ _)
      have : ((AA N P B).card : ℚ) ≤ 5 := by exact_mod_cast (by omega : (AA N P B).card ≤ 5)
      linarith
    rw [← add_sum_erase _ _ hQ]
    have h5 := sum_nonneg hoth
    have h6 : -(2 * n) < val N w n 1 P Q := by
      rcases key Q hQ with h | h | ⟨-, -, h, -⟩
      · linarith
      · exact h.2
      · have : ((RR N P Q).card : ℚ) ≤ 4 := by exact_mod_cast h4
        linarith
    linarith
  · push Not at hQ
    set 𝓑 := (big N).filter fun B => val N w n 1 P B < 0 with h𝓑
    have hbad : ∀ B ∈ 𝓑, Y₀ ∈ B ∧ 2 * n ≤ 3 * ((AA N P B).card : ℚ) ∧
        2 * n + 12 ≤ 3 * ((RR N P B).card : ℚ) ∧
        K τ w (AA N P B) (AA N P B ∪ P)ᶜ - n ≤ val N w n 1 P B := fun B hB => by
      obtain ⟨hB, h⟩ := mem_filter.1 hB
      rcases key B hB with h' | h' | h'
      · linarith
      · have := hQ B hB; omega
      · exact h'
    have hge : ∑ B ∈ 𝓑, val N w n 1 P B ≤ ∑ B ∈ big N, val N w n 1 P B := by
      rw [← sum_filter_add_sum_filter_not (big N) fun B => val N w n 1 P B < 0]
      have : 0 ≤ ∑ B ∈ (big N).filter (fun B => ¬ val N w n 1 P B < 0), val N w n 1 P B :=
        sum_nonneg fun B hB => not_lt.1 (mem_filter.1 hB).2
      linarith
    have hge2 : ∑ B ∈ 𝓑, (K τ w (AA N P B) (AA N P B ∪ P)ᶜ - n) ≤ ∑ B ∈ 𝓑, val N w n 1 P B :=
      sum_le_sum fun B hB => (hbad B hB).2.2.2
    refine lt_of_lt_of_le ?_ (hge2.trans hge)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hdis : ∀ B ∈ 𝓑, ∀ C ∈ 𝓑, B ≠ C → Disjoint (AA N P B) (AA N P C) := fun B hB C hC hne =>
      disjoint_left.2 fun x hx hx' => by
        obtain ⟨a1, a2, -⟩ := mem_filter.1 ((mem_UP N).1 hx)
        have a3 := (mem_filter.1 ((mem_UP N).1 hx')).1
        exact hne (big_eq (mem_filter.1 hB).1 (mem_filter.1 hC).1
          (fun h : N.π x = Y₀ => a2 (by rw [h, hS]; exact mem_singleton_self _)) a1 (hbad B hB).1 a3 (hbad C hC).1)
    rcases le_or_gt 4 𝓑.card with h4 | h4
    · have hinj : Set.InjOn (AA N P) (𝓑 : Set (Finset N.P)) := fun B hB C hC h => by
        by_contra hne
        have h5 := hdis B hB C hC hne
        rw [← h, disjoint_self, bot_eq_empty] at h5
        have := (hbad B hB).2.1
        rw [h5, card_empty, Nat.cast_zero] at this
        linarith
      have h5 := hW.many (𝓑.image (AA N P)) (by rwa [card_image_of_injOn hinj]) (by
          intro X hX Y hY hne
          obtain ⟨B, hB, rfl⟩ := mem_image.1 hX
          obtain ⟨C, hC, rfl⟩ := mem_image.1 hY
          exact hdis B hB C hC fun h => hne (by rw [h])) (by
          intro X hX
          obtain ⟨B, hB, rfl⟩ := mem_image.1 hX
          obtain ⟨-, a, b, -⟩ := hbad B hB
          exact ⟨AA_P, a, by change _ ≤ 3 * ((RR N P B).card : ℚ); linarith⟩)
      rw [card_image_of_injOn hinj, sum_image hinj] at h5
      linarith
    · have h5 : 𝓑.card • (n / 3 + 1 / 6) ≤ ∑ B ∈ 𝓑, K τ w (AA N P B) (AA N P B ∪ P)ᶜ :=
        card_nsmul_le_sum _ _ _ fun B hB => by
          obtain ⟨-, a, b, -⟩ := hbad B hB
          have e : (AA N P B ∪ (AA N P B ∪ P)ᶜ ∪ P)ᶜ = ∅ := by
            ext x; simp only [mem_compl, mem_union, notMem_empty]; tauto
          have := hW.two (AA N P B) (AA N P B ∪ P)ᶜ AA_P RR_P
            (disjoint_left.2 fun x hx h' => mem_compl.1 h' (mem_union_left _ hx)) a
            (by change _ ≤ 3 * ((RR N P B).card : ℚ); linarith) (by rw [e]; simp)
          rw [e, card_empty, Nat.cast_zero, add_zero] at this
          exact this
      rw [nsmul_eq_mul] at h5
      have h6 : (𝓑.card : ℚ) ≤ 3 := by exact_mod_cast (by omega : 𝓑.card ≤ 3)
      nlinarith

end FaceOverlap
