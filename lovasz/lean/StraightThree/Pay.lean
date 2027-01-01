import StraightThree.Count

/-! Three hexagons at every point: what the parts pay and what the blocks get (`STRAIGHT_THREE.md`, section 2). -/

namespace StraightThree

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open StraightOdd (cf Wt cf_compl Wt_compl)
open ExplodeSharp (pw)
open Classical

variable {V T P I : Type u} [Fintype V] [Fintype T] [Fintype P] [Fintype I] {τ : T → Finset V}
  {π : V → P} {b : T → I} {w : V → ℕ}

lemma Sys3.Wt_eq (H : Sys3 τ w) (A : Finset V) : Wt w A = A.card + pw w A := by
  rw [Wt, pw, card_filter, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases H.w12 x with h | h <;> simp [h]

lemma pw_compl (A : Finset V) : pw w A + pw w Aᶜ = pw w univ := by
  simp only [pw, card_filter]; exact sum_add_sum_compl A _

lemma F_le (h3 : ∀ t, (τ t).card = 3) (t : T) (Y : P) : F τ π t Y ≤ 3 :=
  h3 t ▸ card_le_card (filter_subset _ _)

/-- A triple is cut by a part if it has one or two vertices in it. -/
lemma cf_part (h3 : ∀ t, (τ t).card = 3) (Y : P) :
    cf τ (univ.filter fun x => π x = Y) = lY τ π Y + iY τ π Y + sY τ π Y := by
  have h1 : cf τ (univ.filter fun x => π x = Y) = ∑ t, if F τ π t Y = 1 ∨ F τ π t Y = 2 then 1 else 0 := by
    rw [cf, ← card_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and]
    have hle := F_le (π := π) h3 t Y
    have e1 : (∃ x ∈ τ t, π x = Y) ↔ 0 < F τ π t Y := by rw [F_pos, mem_image]
    have e2 : (∃ x ∈ τ t, ¬ π x = Y) ↔ F τ π t Y ≠ 3 := by
      rw [← h3 t, F, Ne, card_filter_eq_iff]; push Not; rfl
    rw [e1, e2]; omega
  rw [h1, lY, iY, sY, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have hle := F_le (π := π) h3 t Y
  interval_cases F τ π t Y <;> by_cases h : In3 τ π t <;> simp [h]

lemma pw_part (Y : P) : pw w (univ.filter fun x => π x = Y) = pY π w Y := by
  rw [pw, pY, filter_filter]

lemma e_zero {Y : P} (h : kY π Y < 3) : eY τ π Y = 0 := by
  rw [eY, card_eq_zero, filter_eq_empty_iff]
  intro t _ ht
  have : F τ π t Y ≤ kY π Y := card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  omega

/-- A part that is on no block. -/
lemma no_block (H : Sys3 τ w) (hs : Function.Surjective π) (Y : P) (h0 : sY τ π Y = 0) :
    6 ≤ 3 * eY τ π Y + lY τ π Y + 2 * iY τ π Y := by
  have hd := deg_part (π := π) H Y
  have hl := two_l (π := π) H Y
  have hk : 0 < kY π Y := by
    obtain ⟨x, hx⟩ := hs Y
    exact card_pos.2 ⟨x, by simp [hx]⟩
  set A := univ.filter fun x => π x = Y with hA
  have hW : Wt w A = kY π Y + pY π w Y := by rw [H.Wt_eq, pw_part]; rfl
  have hp := pw_compl (w := w) A
  rw [H.two, pw_part] at hp
  have hc := cf_part (π := π) H.card3 Y
  rw [← hA] at hc
  have h1 := H.cut A
  rw [hc, hW, pw_part] at h1
  have h2 := H.cut Aᶜ
  rw [cf_compl, compl_compl, hc, hW] at h2
  -- almost all vertices in the part
  have h3 : Fintype.card T ≤ eY τ π Y + (Wt w Aᶜ + 2 * Aᶜ.card) := by
    have e1 : (univ : Finset T) ⊆ (univ.filter fun t => F τ π t Y = 3) ∪
        Aᶜ.biUnion fun x => univ.filter fun t => x ∈ τ t := by
      intro t _
      rw [mem_union]
      by_cases h : F τ π t Y = 3
      · exact Or.inl (by simp [h])
      · refine Or.inr (mem_biUnion.2 ?_)
        have e2 : ∃ x ∈ τ t, ¬ π x = Y := by
          by_contra hcon
          push Not at hcon
          exact h (by rw [F, filter_true_of_mem hcon, H.card3])
        obtain ⟨x, hx, hxY⟩ := e2
        exact ⟨x, by simp [hA, hxY], by simp [hx]⟩
    refine (card_le_card e1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le.trans ?_) _))
    rw [sum_congr rfl fun x _ => H.deg x, sum_add_distrib, sum_const, smul_eq_mul, Wt, mul_comm 2]
  have h4 := H.Wt_eq Aᶜ
  have h5 := card_T H
  have h6 := H.big
  rcases (by omega : kY π Y = 1 ∨ kY π Y = 2 ∨ kY π Y = 3 ∨ 4 ≤ kY π Y) with h | h | h | h
  · have he := e_zero (τ := τ) (π := π) (Y := Y) (by omega)
    rw [h] at hl; omega
  · rw [h] at hl; omega
  · rw [h] at hl; omega
  · by_cases h7 : 3 ≤ Wt w Aᶜ
    · have := h1 (by omega) (by omega)
      have := h2 h7 (by omega)
      omega
    · have h8 : Wt w Aᶜ ≤ 2 := by omega
      have h9 : Aᶜ.card ≤ 2 := by omega
      omega

/-- What a part pays. -/
lemma part_pays (H : Sys3 τ w) (hs : Function.Surjective π) (Y : P) :
    ∑ i, mY τ π b w i Y + 6 ≤
      3 * rY τ π b Y + (3 * eY τ π Y + lY τ π Y + 2 * iY τ π Y + sY τ π Y) := by
  have hd := deg_part (π := π) H Y
  have hl := two_l (π := π) H Y
  have hk : 0 < kY π Y := by
    obtain ⟨x, hx⟩ := hs Y
    exact card_pos.2 ⟨x, by simp [hx]⟩
  have hsum := sum_tY (b := b) (π := π) H.card3 Y
  have hm : ∑ i, mY τ π b w i Y ≤ ∑ i, tY τ π b i Y := sum_le_sum fun i _ => min_le_left _ _
  rcases (by omega : rY τ π b Y = 0 ∨ rY τ π b Y = 1 ∨ 2 ≤ rY τ π b Y) with h | h | h
  · have h1 : ∀ i, tY τ π b i Y = 0 := fun i => tY_zero fun hi => by
      have : i ∈ univ.filter fun i => Y ∈ PB τ π b i := by simp [hi]
      rw [card_eq_zero.1 h] at this
      exact absurd this (notMem_empty _)
    have h2 : sY τ π Y = 0 := by rw [← hsum]; exact sum_eq_zero fun i _ => h1 i
    have h3 := no_block H hs Y h2
    omega
  · obtain ⟨j, hj⟩ := card_eq_one.1 h
    have h1 : ∀ i, i ≠ j → tY τ π b i Y = 0 := fun i hij => tY_zero fun hi => by
      have : i ∈ univ.filter fun i => Y ∈ PB τ π b i := by simp [hi]
      rw [hj, mem_singleton] at this
      exact hij this
    have h2 : tY τ π b j Y = sY τ π Y := by
      rw [← hsum]; exact (sum_eq_single j (fun i _ h => h1 i h) (by simp)).symm
    have h3 : ∑ i, mY τ π b w i Y = mY τ π b w j Y :=
      sum_eq_single j (fun i _ h => by rw [mY, h1 i h, Nat.zero_min]) (by simp)
    have h4 : mY τ π b w j Y ≤ lY τ π Y + iY τ π Y + pY π w Y := by
      refine (min_le_right _ _).trans ?_
      rw [h2]; omega
    rw [h3]
    rw [h3, hsum] at hm
    rcases (by omega : kY π Y = 1 ∨ kY π Y = 2 ∨ 3 ≤ kY π Y) with h | h | h
    · rw [h] at hl; omega
    · rw [h] at hl; omega
    · omega
  · omega

end StraightThree
