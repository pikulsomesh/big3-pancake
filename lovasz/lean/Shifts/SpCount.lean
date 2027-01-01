import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-!
# As many orbits on a space as on its dual

A finite group acts linearly on a finite-dimensional space `Z` over a finite field. It has as many orbits on
`Z` as on the dual space (Brauer). Here this is a comparison of two sets: one that injects into the orbits on
`Z`, and one into which the orbits on the dual space inject.
-/

namespace Shifts

open MulAction Module

theorem card_le_of_dual {F Z Γ : Type*} [Field F] [Finite F] [AddCommGroup Z] [Module F Z]
    [Module.Finite F Z] [Group Γ] [Finite Γ] (ρ : Γ →* (Z ≃ₗ[F] Z)) {P Q : Type*} [Finite Q]
    (α : P → Z) (hα : ∀ p p' l, ρ l (α p) = α p' → p = p') (β : Dual F Z → Q)
    (hβ : ∀ f f', β f = β f' → ∃ l, f'.comp (ρ l).toLinearMap = f) : Nat.card P ≤ Nat.card Q := by
  classical
  let _ : MulAction Γ Z := MulAction.compHom Z ρ
  let _ : MulAction Γ (Dual F Z) :=
    { smul := fun g f => f.comp (ρ g⁻¹).toLinearMap
      one_smul := fun f => by
        show f.comp (ρ 1⁻¹).toLinearMap = f
        rw [inv_one, map_one]; rfl
      mul_smul := fun g h f => by
        show f.comp (ρ (g * h)⁻¹).toLinearMap = (f.comp (ρ h⁻¹).toLinearMap).comp (ρ g⁻¹).toLinearMap
        rw [mul_inv_rev, map_mul]; rfl }
  have : Finite Z := Module.finite_of_finite F
  have : Finite (Dual F Z) := Module.finite_of_finite F
  have hone : ∀ (g : Γ) z, ρ g (ρ g⁻¹ z) = z := fun g z => by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hone' : ∀ (g : Γ) z, ρ g⁻¹ (ρ g z) = z := fun g z => by
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  -- an element fixes as many vectors as functionals
  have key : ∀ g : Γ, Nat.card (fixedBy Z g) = Nat.card (fixedBy (Dual F Z) g) := by
    intro g
    let D : Z →ₗ[F] Z := (ρ g).toLinearMap - LinearMap.id
    have h1 : Nat.card (fixedBy Z g) = Nat.card (LinearMap.ker D) := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
      rw [mem_fixedBy, LinearMap.mem_ker]
      exact sub_eq_zero.symm
    have h2 : Nat.card (fixedBy (Dual F Z) g) = Nat.card (LinearMap.range D).dualAnnihilator := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun f => ?_)
      rw [mem_fixedBy, Submodule.mem_dualAnnihilator]
      constructor
      · rintro h _ ⟨z, rfl⟩
        have h3 := LinearMap.congr_fun h (ρ g z)
        have h3 : f (ρ g⁻¹ (ρ g z)) = f (ρ g z) := h3
        rw [hone'] at h3
        show f (ρ g z - z) = 0
        rw [map_sub, h3, sub_self]
      · intro h
        ext z
        show f (ρ g⁻¹ z) = f z
        have h3 := h _ ⟨ρ g⁻¹ z, rfl⟩
        have h3 : f (ρ g (ρ g⁻¹ z) - ρ g⁻¹ z) = 0 := h3
        rw [hone, map_sub, sub_eq_zero] at h3
        exact h3.symm
    rw [h1, h2, Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker D),
      Module.natCard_eq_pow_finrank (K := F) (V := (LinearMap.range D).dualAnnihilator)]
    congr 1
    have h3 := LinearMap.finrank_range_add_finrank_ker D
    have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range D)
    omega
  have horb : Nat.card (Quotient (orbitRel Γ Z)) = Nat.card (Quotient (orbitRel Γ (Dual F Z))) := by
    have : Fintype Γ := Fintype.ofFinite Γ
    have : Fintype Z := Fintype.ofFinite Z
    have : Fintype (Dual F Z) := Fintype.ofFinite _
    have h1 := sum_card_fixedBy_eq_card_orbits_mul_card_group Γ Z
    have h2 := sum_card_fixedBy_eq_card_orbits_mul_card_group Γ (Dual F Z)
    have h3 : ∑ g : Γ, Fintype.card (fixedBy Z g) = ∑ g : Γ, Fintype.card (fixedBy (Dual F Z) g) :=
      Finset.sum_congr rfl fun g _ => by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, key]
    rw [h1, h2] at h3
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos h3
  have h1 : Nat.card P ≤ Nat.card (Quotient (orbitRel Γ Z)) := by
    refine Nat.card_le_card_of_injective (fun p => Quotient.mk'' (α p)) fun p p' h => ?_
    obtain ⟨l, hl⟩ := (Quotient.eq''.1 h : orbitRel Γ Z (α p) (α p'))
    exact (hα p' p l hl).symm
  have h2 : Nat.card (Quotient (orbitRel Γ (Dual F Z))) ≤ Nat.card Q := by
    refine Nat.card_le_card_of_injective (fun q => β q.out) fun q q' h => ?_
    obtain ⟨l, hl⟩ := hβ _ _ h
    rw [← Quotient.out_eq' q, ← Quotient.out_eq' q']
    refine Quotient.eq''.2 ⟨l⁻¹, ?_⟩
    show q'.out.comp (ρ l⁻¹⁻¹).toLinearMap = q.out
    rw [inv_inv]; exact hl
  exact h1.trans (horb.le.trans h2)

end Shifts

#print axioms Shifts.card_le_of_dual
