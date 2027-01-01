import StraightThree.Pay

/-! Three hexagons at every point: what a block gets (`STRAIGHT_THREE.md`, section 2). -/

namespace StraightThree

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open StraightOdd (cf Wt cf_compl Wt_compl)
open ExplodeSharp (pw)
open Classical

variable {V T P I : Type u} [Fintype V] [Fintype T] [Fintype P] [Fintype I] {τ : T → Finset V}
  {π : V → P} {b : T → I} {w : V → ℕ}

/-- The part pays its outgoing triples. -/
def Inn (τ : T → Finset V) (π : V → P) (b : T → I) (w : V → ℕ) (i : I) (Y : P) : Prop :=
  lY τ π Y + iY τ π Y + sY τ π Y + pY π w Y - tY τ π b i Y < tY τ π b i Y

/-- What a triple of a block with `c` vertices in the chosen parts gives besides the cut. -/
def bo (c : ℕ) : ℕ := if c = 0 then 3 else if c = 1 then 1 else 0

lemma card_d (h3 : ∀ t, (τ t).card = 3) (Y : P) :
    lY τ π Y + iY τ π Y + sY τ π Y = (univ.filter fun t => F τ π t Y = 1 ∨ F τ π t Y = 2).card := by
  rw [lY, iY, sY, card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have hle := F_le (π := π) h3 t Y
  interval_cases F τ π t Y <;> by_cases h : In3 τ π t <;> simp [h]

/-- The triples of a block at a part are among the triples with one vertex in it. -/
lemma d_split (h3 : ∀ t, (τ t).card = 3) (i : I) (Y : P) :
    lY τ π Y + iY τ π Y + sY τ π Y = tY τ π b i Y +
      (univ.filter fun t => (F τ π t Y = 1 ∨ F τ π t Y = 2) ∧ t ∉ TB τ π b i).card := by
  rw [card_d h3, tY, ← card_filter_add_card_filter_not (s := univ.filter fun t => F τ π t Y = 1 ∨ F τ π t Y = 2)
    fun t => t ∈ TB τ π b i, filter_filter, filter_filter]
  congr 2
  ext t
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, F_pos.1 (by omega)⟩
  · rintro ⟨h1, h2⟩
    have := F_in3 (π := π) (h3 t) (mem_TB.1 h1).1 Y
    rw [ite_eq_left h2] at this
    exact ⟨Or.inl this, h1⟩

/-- The payments for a block are at least the cut around the chosen parts. -/
lemma block_cut (h3 : ∀ t, (τ t).card = 3) (i : I) {A : Finset V}
    (hA : A = univ.filter fun x => Inn τ π b w i (π x)) :
    cf τ A + pw w A + ∑ t ∈ TB τ π b i, bo (τ t ∩ A).card ≤ ∑ Y, mY τ π b w i Y := by
  have hmem : ∀ x, x ∈ A ↔ Inn τ π b w i (π x) := fun x => by rw [hA]; simp
  have e1 : ∀ Y, mY τ π b w i Y = (if Inn τ π b w i Y then pY π w Y else 0) +
      ∑ t, if Inn τ π b w i Y then (if (F τ π t Y = 1 ∨ F τ π t Y = 2) ∧ t ∉ TB τ π b i then 1 else 0)
        else if t ∈ TB τ π b i ∧ Y ∈ (τ t).image π then 1 else 0 := by
    intro Y
    have h1 := d_split (b := b) (π := π) h3 i Y
    by_cases h : Inn τ π b w i Y
    · simp only [ite_eq_left h]
      rw [← card_filter]
      have h2 := h
      unfold Inn at h2
      rw [mY, min_eq_right h2.le]; omega
    · simp only [ite_eq_right h]
      rw [← card_filter, zero_add]
      have h2 := h
      unfold Inn at h2
      rw [mY, min_eq_left (by omega), tY]
      congr 1; ext t; simp
  have e2 : pw w A = ∑ Y, if Inn τ π b w i Y then pY π w Y else 0 := by
    rw [pw, card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    refine sum_congr rfl fun Y _ => ?_
    split_ifs with h
    · rw [pY]; congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, hmem]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ h, h2⟩, h1⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hxY
      exact h (hxY ▸ (hmem x).1 (mem_filter.1 hx).1)
  rw [sum_congr rfl fun Y _ => e1 Y, sum_add_distrib, ← e2, sum_comm]
  have e3 : ∑ t ∈ TB τ π b i, bo (τ t ∩ A).card = ∑ t, if t ∈ TB τ π b i then bo (τ t ∩ A).card else 0 := by
    rw [← sum_filter]; congr 1; ext t; simp
  rw [e3, cf, card_filter, add_right_comm, ← sum_add_distrib, add_comm]
  refine Nat.add_le_add_left (sum_le_sum fun t _ => ?_) _
  by_cases ht : t ∈ TB τ π b i
  · -- a triple of the block
    have hI := (mem_TB.1 ht).1
    have hinj : Set.InjOn π (τ t) := card_image_iff.1 (hI.trans (h3 t).symm)
    have h5 : ∑ Y, (if Inn τ π b w i Y then (if (F τ π t Y = 1 ∨ F τ π t Y = 2) ∧ t ∉ TB τ π b i then 1 else 0)
        else if t ∈ TB τ π b i ∧ Y ∈ (τ t).image π then 1 else 0) =
        (τ t \ A).card := by
      rw [← card_image_of_injOn (hinj.mono (coe_subset.2 sdiff_subset)), card_eq_sum_ones, ← sum_filter_add_sum_filter_not
        univ fun Y => Y ∈ (τ t \ A).image π]
      have h6 : ∀ Y, Y ∈ (τ t \ A).image π ↔ Y ∈ (τ t).image π ∧ ¬ Inn τ π b w i Y := by
        intro Y
        simp only [mem_image, mem_sdiff, hmem]
        constructor
        · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨x, h1, rfl⟩, h2⟩
        · rintro ⟨⟨x, h1, rfl⟩, h2⟩; exact ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [sum_congr (g := fun _ => 1) rfl fun Y hY => ?_, sum_congr (g := fun _ => 0)
        (s₁ := univ.filter fun Y => ¬ Y ∈ (τ t \ A).image π) rfl fun Y hY => ?_, sum_const_zero, add_zero]
      · congr 1; ext Y; simp
      · have h7 := (mem_filter.1 hY).2
        rw [h6] at h7
        split_ifs with k1 k2 k3
        · exact absurd ht k2.2
        · rfl
        · exact absurd ⟨k3.2, k1⟩ h7
        · rfl
      · obtain ⟨h7, h8⟩ := (h6 Y).1 (mem_filter.1 hY).2
        rw [ite_eq_right h8, ite_eq_left ⟨ht, h7⟩]
    rw [h5, ite_eq_left ht]
    have h6 : (τ t ∩ A).card + (τ t \ A).card = 3 := by rw [card_inter_add_card_sdiff, h3]
    by_cases h7 : (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A
    · rw [ite_eq_left h7]
      obtain ⟨⟨x, hx, hxA⟩, y, hy, hyA⟩ := h7
      have k1 : 0 < (τ t ∩ A).card := card_pos.2 ⟨x, mem_inter.2 ⟨hx, hxA⟩⟩
      have k2 : 0 < (τ t \ A).card := card_pos.2 ⟨y, mem_sdiff.2 ⟨hy, hyA⟩⟩
      unfold bo; split_ifs <;> omega
    · rw [ite_eq_right h7]
      have k1 : (τ t ∩ A).card = 0 ∨ (τ t \ A).card = 0 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨x, hx⟩ := card_pos.1 (Nat.pos_of_ne_zero hcon.1)
        obtain ⟨y, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero hcon.2)
        exact h7 ⟨⟨x, (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩, y, (mem_sdiff.1 hy).1, (mem_sdiff.1 hy).2⟩
      unfold bo; split_ifs <;> omega
  · rw [ite_eq_right ht, add_zero]
    by_cases h7 : (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A
    · rw [ite_eq_left h7]
      obtain ⟨⟨x, hx, hxA⟩, y, hy, hyA⟩ := h7
      refine le_trans ?_ (single_le_sum (f := fun Y => if Inn τ π b w i Y then
        (if (F τ π t Y = 1 ∨ F τ π t Y = 2) ∧ t ∉ TB τ π b i then 1 else 0)
        else if t ∈ TB τ π b i ∧ Y ∈ (τ t).image π then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ (π x)))
      have k1 : 0 < F τ π t (π x) := F_pos.2 (mem_image_of_mem _ hx)
      have k2 : F τ π t (π x) ≠ 3 := fun k => by
        have k3 : ∀ z ∈ τ t, π z = π x := by
          have := (card_filter_eq_iff (s := τ t) (p := fun z => π z = π x)).1 (k.trans (h3 t).symm)
          exact fun z hz => this z hz
        exact hyA ((hmem y).2 (k3 y hy ▸ (hmem x).1 hxA))
      have k3 := F_le (π := π) h3 t (π x)
      rw [ite_eq_left ((hmem x).1 hxA), ite_eq_left ⟨by omega, ht⟩]
    · rw [ite_eq_right h7]; exact Nat.zero_le _

/-- Triples with one or two vertices in `A` are cut. -/
lemma cf_small (h3 : ∀ t, (τ t).card = 3) {A : Finset V} (hA : A.card ≤ 2) :
    cf τ A = (univ.filter fun t => ∃ x ∈ τ t, x ∈ A).card := by
  rw [cf]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  by_contra hcon
  push Not at hcon
  have := card_le_card (fun x hx => hcon x hx : τ t ⊆ A)
  rw [h3] at this; omega

/-- **What a block gets.** At least six units, or all its parts pay their outgoing triples. -/
lemma block_pays (H : Sys3 τ w) (hs : Function.Surjective π) (i : I) (h2 : 2 ≤ (TB τ π b i).card)
    (hg : ∀ Y, (∀ t ∈ TB τ π b i, Y ∈ (τ t).image π) → 3 ≤ (TB τ π b i).card) :
    6 ≤ ∑ Y, mY τ π b w i Y ∨ ∀ Y, Inn τ π b w i Y := by
  set A := univ.filter fun x => Inn τ π b w i (π x) with hA
  have hmem : ∀ x, x ∈ A ↔ Inn τ π b w i (π x) := fun x => by rw [hA]; simp
  have hcut := block_cut H.card3 i hA
  have hW := H.Wt_eq A
  have hW' := H.Wt_eq Aᶜ
  have hp := pw_compl (w := w) A
  rw [H.two] at hp
  by_cases h3 : 3 ≤ Wt w A ∧ 2 ≤ Wt w Aᶜ
  · have := H.cut A h3.1 h3.2
    exact Or.inl (by omega)
  by_cases h4 : Wt w Aᶜ ≤ 1
  · rcases Nat.eq_zero_or_pos Aᶜ.card with h5 | h5
    · refine Or.inr fun Y => ?_
      obtain ⟨x, rfl⟩ := hs Y
      refine (hmem x).1 ?_
      by_contra hx
      have := card_pos.2 ⟨x, mem_compl.2 hx⟩
      omega
    · obtain ⟨y, hy⟩ := card_eq_one.1 (by omega : Aᶜ.card = 1)
      have h6 : cf τ A = 3 := by
        rw [← cf_compl, cf_small H.card3 (by omega), hy]
        have h7 : w y = 1 := by
          rw [hy, Wt, sum_singleton] at h4
          rcases H.w12 y with h | h <;> omega
        have h8 : (univ.filter fun t => y ∈ τ t).card = 3 := by rw [H.deg y, h7]
        refine Eq.trans ?_ h8
        congr 1; ext t; simp
      exact Or.inl (by omega)
  have h5 : A.card ≤ 2 := by omega
  have h6 := cf_small (τ := τ) H.card3 h5
  refine Or.inl ?_
  rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2) with h | h | h
  · have h7 : ∑ t ∈ TB τ π b i, bo (τ t ∩ A).card = ∑ t ∈ TB τ π b i, 3 :=
      sum_congr rfl fun t _ => by rw [card_eq_zero.1 h, inter_empty]; rfl
    rw [h7, sum_const, smul_eq_mul] at hcut
    omega
  · obtain ⟨x, hx⟩ := card_eq_one.1 h
    have h7 : cf τ A = w x + 2 := by
      rw [h6, hx, ← H.deg x]; congr 1; ext t; simp
    have h8 : 1 ≤ w x := by rcases H.w12 x with h | h <;> omega
    have h9 : ∀ t ∈ TB τ π b i, 1 ≤ bo (τ t ∩ A).card := fun t _ => by
      have : (τ t ∩ A).card ≤ 1 := h ▸ card_le_card inter_subset_right
      unfold bo; split_ifs <;> omega
    have h10 : 3 ≤ ∑ t ∈ TB τ π b i, bo (τ t ∩ A).card := by
      by_cases h11 : ∀ t ∈ TB τ π b i, π x ∈ (τ t).image π
      · refine (hg _ h11).trans ?_
        rw [card_eq_sum_ones]; exact sum_le_sum h9
      · push Not at h11
        obtain ⟨t, ht, hxt⟩ := h11
        refine le_trans ?_ (single_le_sum (f := fun t => bo (τ t ∩ A).card) (fun _ _ => Nat.zero_le _) ht)
        have : τ t ∩ A = ∅ := by
          rw [hx]; exact inter_singleton_of_notMem fun hxt' => hxt (mem_image_of_mem _ hxt')
        rw [this]; exact le_rfl
    omega
  · obtain ⟨x, y, hxy, hA2⟩ := card_eq_two.1 h
    have h7 : w x + 2 + (w y + 2) ≤ cf τ A + 1 := by
      rw [h6, hA2, ← H.deg x, ← H.deg y, ← card_union_add_card_inter]
      refine Nat.add_le_add (card_le_card fun t ht => ?_) ?_
      · simp only [mem_union, mem_filter, mem_univ, true_and] at ht ⊢
        rcases ht with ht | ht
        exacts [⟨x, ht, by simp⟩, ⟨y, ht, by simp⟩]
      · rw [← filter_and]; exact H.cod x y hxy
    have h8 : 1 ≤ w x ∧ 1 ≤ w y := by
      constructor
      · rcases H.w12 x with h | h <;> omega
      · rcases H.w12 y with h | h <;> omega
    have h9 : 1 ≤ ∑ t ∈ TB τ π b i, bo (τ t ∩ A).card := by
      obtain ⟨t, ht, hxt⟩ : ∃ t ∈ TB τ π b i, ¬ (x ∈ τ t ∧ y ∈ τ t) := by
        by_contra hcon
        push Not at hcon
        have := card_le_card (fun t ht => by simpa using hcon t ht :
          TB τ π b i ⊆ univ.filter fun t => x ∈ τ t ∧ y ∈ τ t)
        have := H.cod x y hxy
        omega
      refine le_trans ?_ (single_le_sum (f := fun t => bo (τ t ∩ A).card) (fun _ _ => Nat.zero_le _) ht)
      have h10 : (τ t ∩ A).card ≤ 1 := by
        by_contra hcon
        have h11 : τ t ∩ A = A := eq_of_subset_of_card_le inter_subset_right (by omega)
        have h12 : A ⊆ τ t := by rw [← h11]; exact inter_subset_left
        exact hxt ⟨h12 (by rw [hA2]; simp), h12 (by rw [hA2]; simp)⟩
      unfold bo; split_ifs <;> omega
    omega

end StraightThree
