import EvenAll.Root
import EvenAll.Outer

/-! The conditions of the abstract count for the double cover, with the condition on the number of
points replaced by a bound for sheets. -/

namespace EvenAll

universe u

open Finset HardCase Explode
open Classical

set_option linter.unusedSectionVars false

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

lemma toSysY' (E : Dbl σ w τ π κ kT) (S : SysX σ w n u)
    (hcut : ∀ A : Finset V, n ≤ 100 * ∑ x ∈ A, w x → n ≤ 100 * ∑ x ∈ Aᶜ, w x →
      u * (200 * n) ≤ (univ.filter fun t => (∃ x ∈ σ t, x ∈ A) ∧ ∃ x ∈ σ t, x ∉ A).card)
    (hsheet : ∀ A : Finset V', 100 * (out π A).card < n → 100 * (out π Aᶜ).card < n →
      u * (100 * n) ≤ cutc τ A) :
    SysY τ n u := by
  have hw := S.w12
  refine ⟨E.card3 S.card3, S.upos, S.hn, fun x => ?_, fun x y hxy => ?_, ?_, fun A h1 h2 => ?_⟩
  · have h1 := E.deg S.card3 hw x
    have h2 := S.deg (π x)
    have h3 : 1 * u ≤ n * u := Nat.mul_le_mul_right _ (by have := S.hn; omega)
    have h4 : u * n = n * u := mul_comm _ _
    rcases hw (π x) with h | h
    · rw [h] at h1 h2
      simp only [Nat.sub_self, mul_zero, mul_one, one_mul, add_zero] at h1 h2
      omega
    · rw [h] at h1 h2
      have h5 : u * (n * 2) = 2 * (n * u) := by ring
      omega
  · by_cases h : π x = π y
    · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun t _ ⟨h1, h2⟩ => hxy (E.injOn S.card3 t h1 h2 h)
    · refine le_trans (card_le_card fun t ht => ?_) ((S.cod _ _ h).trans
        (Nat.mul_le_mul_left u (?_ : w (π x) * w (π y) ≤ 4)))
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
        rw [mem_filter, E.im]
        exact ⟨mem_univ _, mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩
      · rcases hw (π x) with h | h <;> rcases hw (π y) with h' | h' <;> rw [h, h'] <;> norm_num
  · rw [E.card hw]; exact S.tot
  · have fin : ∀ A : Finset V', n ≤ 100 * A.card → n ≤ 100 * ∑ W ∈ (A.image π)ᶜ, w W →
        u * (100 * n) ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card := by
      intro A h1 h2
      obtain ⟨h3, h4⟩ := E.cut hw A
      have h5 := hcut (A.image π) (by omega) h2
      have h6 : u * (200 * n) = 2 * (u * (100 * n)) := by ring
      omega
    by_cases h3 : n ≤ 100 * ∑ W ∈ (A.image π)ᶜ, w W
    · exact fin A h1 h3
    by_cases h4 : n ≤ 100 * ∑ W ∈ (Aᶜ.image π)ᶜ, w W
    · refine (fin Aᶜ h2 h4).trans (le_of_eq ?_)
      congr 1; ext t
      simp only [mem_filter, mem_univ, true_and, mem_compl, not_not]
      exact and_comm
    rw [← card_out E hw] at h3 h4
    exact hsheet A (by omega) (by omega)

end EvenAll
