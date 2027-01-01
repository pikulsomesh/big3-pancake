import Shifts.Symmetric
import Shifts.Extend

/-!
# Climbing up the alternating groups

`S` is a set of even permutations that is closed under conjugation by all permutations, and no element
of `S` moves more points than `A` has. If the even permutations of `A` have the required tours, so have
the even permutations of every larger set.
-/

open Equiv

namespace Shifts

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The even permutations that move only points of `A`, as a group of permutations. -/
def evenFix (A : Finset α) : Subgroup (Perm α) := fixOut A ⊓ alternatingGroup α

lemma mem_evenFix {A : Finset α} {g : Perm α} :
    g ∈ evenFix A ↔ g ∈ fixOut A ∧ g ∈ alternatingGroup α := Iff.rfl

lemma evenFix_univ : evenFix (Finset.univ : Finset α) = alternatingGroup α := by
  rw [evenFix, fixOut_univ, top_inf_eq]

omit [Fintype α] in
/-- Some permutation of `A` moves two given points to two given points. -/
lemma exists_move_two {A : Finset α} {a a' b b' : α} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ A)
    (hb' : b' ∈ A) (h : a ≠ a') (h' : b ≠ b') : ∃ g ∈ fixOut A, g a = b ∧ g a' = b' := by
  have h1 : swap a b a' ≠ b := fun e => h ((swap a b).injective (by rw [swap_apply_left, e]))
  refine ⟨swap (swap a b a') b' * swap a b,
    mul_mem (swap_mem (apply_mem (swap_mem ha hb) ha') hb') (swap_mem ha hb), ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne h1.symm h']
  · rw [Perm.mul_apply, swap_apply_left]

/-- Some even permutation of a set of at least three points moves one given point to another. -/
lemma exists_even_move {A : Finset α} (hA : 3 ≤ A.card) {a b : α} (ha : a ∈ A) (hb : b ∈ A) :
    ∃ g ∈ evenFix A, g a = b := by
  by_cases hab : a = b
  · exact ⟨1, one_mem _, hab⟩
  obtain ⟨c, hc, hcab⟩ : ∃ c ∈ A, c ∉ ({a, b} : Finset α) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have := Finset.card_le_two (a := a) (b := b)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcab
  refine ⟨three (Ne.symm hab) (Ne.symm hcab.2) (Ne.symm hcab.1),
    ⟨mem_evenOut.1 (three_mem_evenOut _ _ _ hb ha hc), (three _ _ _).2⟩, three_b _ _ _⟩

/-- **One more point at a time.** -/
theorem even_up {S : Set (Perm α)} (h1 : (1 : Perm α) ∈ S) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : Perm α, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (heven : ∀ s ∈ S, s ∈ alternatingGroup α)
    {V : Type*} [Finite V] [MulAction (Perm α) V] {A : Finset α} (hA : 2 ≤ A.card)
    (hcard : ∀ s ∈ S, s.support.card ≤ A.card) {σ : Perm α} (hσ : σ ∈ S) (hσA : σ ∈ fixOut A)
    (hσ1 : σ ≠ 1) (hgen : evenFix A ≤ Subgroup.closure (S ∩ evenFix A))
    (hfull : EdgeFull S (evenFix A) V) :
    ∀ B : Finset α, A ⊆ B →
      evenFix B ≤ Subgroup.closure (S ∩ evenFix B) ∧ EdgeFull S (evenFix B) V := by
  intro B hAB
  induction h : (B \ A).card generalizing B with
  | zero =>
    have : B = A := (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h)).antisymm hAB
    rw [this]; exact ⟨hgen, hfull⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ : (B \ A).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.1 hp
    have hAe : A ⊆ B.erase p := fun x hx => Finset.mem_erase.2 ⟨fun e => hpA (e ▸ hx), hAB hx⟩
    have hBcard : A.card < B.card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hAB).2 ⟨p, hpB, hpA⟩)
    obtain ⟨g1, g2⟩ := ih (B.erase p) hAe (by
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hp, h]; omega)
    have hle : evenFix (B.erase p) ≤ evenFix B :=
      inf_le_inf_right _ (fixOut_mono (Finset.erase_subset p B))
    obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
      by_contra hc
      push Not at hc
      exact hσ1 (Perm.ext hc)
    have haA : a ∈ A := by by_contra h'; exact ha (hσA a h')
    have hcos : ∀ k ∈ evenFix B, k ∉ evenFix (B.erase p) →
        ∃ s ∈ S, s ∈ evenFix B ∧ ∃ h ∈ evenFix (B.erase p), s = h * k := by
      intro k hk hkH
      have hb : k⁻¹ p ∈ B := apply_mem (inv_mem hk.1) hpB
      have hbp : k⁻¹ p ≠ p := fun h' => hkH ⟨mem_fixOut_erase hk.1 (by
        rw [Perm.inv_eq_iff_eq] at h'; exact h'.symm), hk.2⟩
      obtain ⟨g, hg, e1, e2⟩ := exists_move_two (hAB haA) (hAB (apply_mem hσA haA)) hb hpB ha.symm hbp
      have hsS := hconj g σ hσ
      have hsB : g * σ * g⁻¹ ∈ evenFix B :=
        ⟨(fixOut B).mul_mem ((fixOut B).mul_mem hg (fixOut_mono hAB hσA)) ((fixOut B).inv_mem hg),
          heven _ hsS⟩
      have hsp : (g * σ * g⁻¹) (k⁻¹ p) = p := by
        rw [Perm.mul_apply, Perm.mul_apply, (Perm.inv_eq_iff_eq).2 e1.symm, e2]
      refine ⟨_, hsS, hsB, g * σ * g⁻¹ * k⁻¹, ⟨mem_fixOut_erase (mul_mem hsB.1 (inv_mem hk.1)) hsp,
        (alternatingGroup α).mul_mem hsB.2 ((alternatingGroup α).inv_mem hk.2)⟩, by rw [inv_mul_cancel_right]⟩
    have hcj : ∀ s ∈ S, s ∈ evenFix B → ∃ k ∈ evenFix B, k * s * k⁻¹ ∈ evenFix (B.erase p) := by
      intro s hs hsB
      obtain ⟨w, hw, hws⟩ : ∃ w ∈ B, w ∉ s.support :=
        Finset.exists_mem_notMem_of_card_lt_card ((hcard s hs).trans_lt hBcard)
      rw [Perm.notMem_support] at hws
      obtain ⟨k, hk, e⟩ := exists_even_move (by omega) hw hpB
      refine ⟨k, hk, mem_fixOut_erase (mul_mem (mul_mem hk.1 hsB.1) (inv_mem hk.1)) ?_,
        (alternatingGroup α).mul_mem ((alternatingGroup α).mul_mem hk.2 hsB.2)
          ((alternatingGroup α).inv_mem hk.2)⟩
      rw [Perm.mul_apply, Perm.mul_apply, (Perm.inv_eq_iff_eq).2 e.symm, hws, e]
    exact ⟨gen_step hle g1 hcos, g2.step h1 hS hconj hle g1 hcos hcj⟩

/-- From all sets with an action of the full symmetric group to sets with an action of the alternating
group. -/
theorem even_allEdges {S : Set (Perm α)} {V : Type*} [Finite V] [MulAction (alternatingGroup α) V]
    [MulAction.IsPretransitive (alternatingGroup α) V]
    (h : ∀ L : Subgroup (Perm α), EdgeFull S (alternatingGroup α) (Perm α ⧸ L)) :
    AllEdges {s : alternatingGroup α | (s : Perm α) ∈ S} V := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · exact fun x => (hV.false x).elim
  obtain ⟨L, i, hi, he⟩ := exists_extension (alternatingGroup α).subtype Subtype.val_injective x₀
  refine AllEdges.of_edgeFull (S := S) (alternatingGroup α).subtype i hi he ?_
  rw [Subgroup.range_subtype]; exact h L

end Shifts
