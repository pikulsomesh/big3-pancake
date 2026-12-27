import VertexLink.Atom
import VertexLink.Numbers

/-! The numbers for Theorem A of `lovasz/VERTEX_LINK.md` when `m = 8` or `m = 10`. -/

namespace VertexLink

open Finset
open Classical

variable {V : Type*} [Fintype V] {G : Type*} [Group G] [MulAction G V] {E : V → V → Prop} {m : ℕ}

namespace Surf
variable {w z₀ : V} {g : ℕ → V} {K : Finset V} {P : Finset (Finset V)}

set_option maxHeartbeats 1000000 in
theorem parts_small (H : Surf G E m 2 2) (hS : Swap G E) (hm : m = 8 ∨ m = 10) (Q : Pocket E m w z₀ g) (hw : w ∈ K)
    (hN : nb E w ⊆ K) (hg : ∀ k < 3, g k ∈ K) (hP : Parts E K P) (h2 : 2 * P.card + 3 ≤ K.card) :
    P.card + (m + 4) ≤ K.card + 1 := by
  by_contra hcon
  push Not at hcon
  have hm8 : 8 ≤ m := by omega
  have hK := H.card_rest hw hN
  set t := (rest E w K).card with ht
  obtain ⟨P', hs, hc⟩ := exists_subset_card_eq (by omega : t - 1 ≤ P.card)
  have ht3 : 3 ≤ t := by
    have : (range 3).image g ⊆ rest E w K := fun y hy => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      have hk := mem_range.1 hk
      exact mem_rest.2 ⟨hg k hk, (Q.off k hk).1, (Q.off k hk).2⟩
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_image_of_injOn, card_range]
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    exact Q.rot.inj i (by omega) j (by omega) h
  have hP' := hP.mono hs
  have hG := H.bound_G' hm8 Q hw hN hg hP'
  have hD := H.bound_D hm8 Q hw hN hg hP'
  rw [hc] at hG
  rw [← ht] at hG hD
  have htm : t ≤ m := by omega
  obtain ⟨C₀, hC₀, hmin⟩ := exists_min_image P' card (card_pos.1 (by omega))
  have hB := H.bound_B hw hN hP' hC₀
  rw [← ht] at hB
  have h0 : 1 ≤ C₀.card := card_pos.2 (hP'.ne _ hC₀)
  have hC : ∀ C ∈ P'.erase C₀, 2 * m + 2 ≤ C.card + C₀.card + 6 + t ∧ C₀.card ≤ C.card := fun C hC => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hC
    have := H.bound_C hw hN hP' h2 hC₀ h1
    exact ⟨by omega, hmin C h2⟩
  have hcomp : ∀ C ∈ P', m ≤ Cᶜ.card := fun C hC =>
    le_trans (by omega) (card_le_card (fun x hx => mem_compl.2 fun h => hP'.out C hC x h hx : K ⊆ Cᶜ))
  have cut : ∀ k, 1 ≤ k → 3 * k ≤ m + 3 → ∀ C ∈ P', k ≤ C.card → k * (m + 1 - k) ≤ out E C := fun k h1 h3 C hC h4 =>
    H.out_simple h1 h3 C h4 (by have := hcomp C hC; omega)
  have hsum : ∀ φ : ℕ, (∀ C ∈ P'.erase C₀, φ ≤ out E C) → out E C₀ + (t - 2) * φ ≤ ∑ C ∈ P', out E C := by
    intro φ hφ
    rw [← add_sum_erase _ _ hC₀]
    refine Nat.add_le_add_left ?_ _
    have := card_nsmul_le_sum _ _ _ hφ
    rwa [card_erase_of_mem hC₀, hc, smul_eq_mul, show t - 1 - 1 = t - 2 by omega] at this
  -- parts with two points have many neighbours
  have big : 2 ≤ C₀.card → (t - 1) * (m + 2) ≤ ∑ C ∈ P', (Tutte.bdry E C).card := by
    intro h
    have h1 : ∀ C ∈ P', m + 2 ≤ (Tutte.bdry E C).card := by
      intro C hC
      obtain ⟨C', hC', hne⟩ : ∃ C' ∈ P', C' ≠ C := by
        by_contra hcon
        push Not at hcon
        have : P' ⊆ {C} := fun X hX => mem_singleton.2 (hcon X hX)
        have := card_le_card this
        rw [card_singleton] at this; omega
      refine H.many_nb hS hm C (h.trans (hmin C hC)) ((h.trans (hmin C' hC')).trans (card_le_card fun x hx => ?_))
      refine Tutte.mem_far.2 ⟨fun h => hne (hP'.disj _ hC' _ hC x hx h), fun y hy hyx => ?_⟩
      exact (hP'.closed C hC y hy x hyx).elim (fun h => hne (hP'.disj _ hC' _ hC x hx h)) (hP'.out C' hC' x hx)
    have := card_nsmul_le_sum _ _ _ h1
    rwa [hc, smul_eq_mul] at this
  have c1 := cut 1 le_rfl (by omega) C₀ hC₀ h0
  rcases hm with rfl | rfl
  · have : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] at hG hD hsum big hB
    · have := big (by omega); omega
    · have := big (by omega); omega
    · have := big (by omega); omega
    · have := hsum 18 fun C hC' => cut 3 (by norm_num) (by norm_num) C (mem_of_mem_erase hC') (by have := hC C hC'; omega)
      omega
    · have := hsum 18 fun C hC' => cut 3 (by norm_num) (by norm_num) C (mem_of_mem_erase hC') (by have := hC C hC'; omega)
      omega
    · rcases h0.eq_or_lt with h1 | h1
      · have := hsum 18 fun C hC' => cut 3 (by norm_num) (by norm_num) C (mem_of_mem_erase hC') (by have := hC C hC'; omega)
        omega
      · have := hsum 14 fun C hC' => cut 2 (by norm_num) (by norm_num) C (mem_of_mem_erase hC') (by have := hC C hC'; omega)
        have := cut 2 (by norm_num) (by norm_num) C₀ hC₀ h1
        omega
  · have : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [h] at hG hD hsum big hB
    · have := big (by omega); omega
    · have := big (by omega); omega
    · have := big (by omega); omega
    · have := big (by omega); omega
    · have := big (by omega); omega
    · have := hsum 28 fun C hC' => cut 4 (by norm_num) (by norm_num) C (mem_of_mem_erase hC') (by have := hC C hC'; omega)
      omega
    · have := hsum 28 fun C hC' => cut 4 (by norm_num) (by norm_num) C (mem_of_mem_erase hC') (by have := hC C hC'; omega)
      omega
    · have := hsum 24 fun C hC' => cut 3 (by norm_num) (by norm_num) C (mem_of_mem_erase hC') (by have := hC C hC'; omega)
      omega

end Surf
end VertexLink

#print axioms VertexLink.Surf.parts_small
