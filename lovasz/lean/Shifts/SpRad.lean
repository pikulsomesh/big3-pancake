import Shifts.SpGroup

/-!
# Symplectic transvections: subspaces with a radical

If `U` contains a vector `r₀ ≠ 0` orthogonal to all of `U`, and all smaller subspaces are good, then `U` is
good. Choose `z` with `B(r₀, z) = 1`. The elements that move `z` by a multiple of `r₀` form a subgroup `H`,
the product of the transvections along `r₀` and the group of a smaller subspace, and each coset of `H`
contains a transvection.
-/

open Equiv

namespace Shifts.Symp

universe v

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {B : W →ₗ[F] W →ₗ[F] F}
  {U : Submodule F W}

/-- The elements that move `z` by a multiple of `r₀`. -/
def shiftStab (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) {r₀ : W} (hr₀ : ∀ u ∈ U, B r₀ u = 0) (z : W) :
    Subgroup (grp B U) where
  carrier := {g | ∃ c : F, g • z = z + c • r₀}
  one_mem' := ⟨0, by rw [one_smul, zero_smul, add_zero]⟩
  mul_mem' := fun {g h} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by
    rw [mul_smul, hd, smul_add, hc, smul_scalar, fix_perp hnd g hr₀, add_smul, add_assoc]⟩
  inv_mem' := fun {g} ⟨c, hc⟩ => ⟨-c, by
    rw [inv_smul_eq_iff, smul_add, hc, smul_scalar, fix_perp hnd g hr₀, neg_smul, add_neg_cancel_right]⟩

/-- The transvections along `r₀`. -/
def rootGroup (hB : B.IsAlt) (U : Submodule F W) (r₀ : W) : Subgroup (grp B U) where
  carrier := {g | ∃ μ : F, ∀ x : W, g • x = x + (μ * B r₀ x) • r₀}
  one_mem' := ⟨0, fun x => by rw [one_smul, zero_mul, zero_smul, add_zero]⟩
  mul_mem' := fun {g h} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, fun x => by
    rw [mul_smul, hd, hc, map_add, map_smul, hB r₀, smul_zero, add_zero, add_mul, add_smul, add_assoc,
      add_comm ((d * B r₀ x) • r₀)]⟩
  inv_mem' := fun {g} ⟨c, hc⟩ => ⟨-c, fun x => by
    rw [inv_smul_eq_iff, hc, map_add, map_smul, hB r₀, smul_zero, add_zero, neg_mul, neg_smul,
      neg_add_cancel_right]⟩

variable {r₀ z : W}

lemma shiftStab_full (hB : B.IsAlt) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hrU : r₀ ∈ U)
    (hr₀ : ∀ u ∈ U, B r₀ u = 0) (hz : B r₀ z = 1) (hM : Good.{v} B (U ⊓ LinearMap.ker (B z))) :
    shiftStab hnd hr₀ z ≤ Subgroup.closure (trv B U ∩ shiftStab hnd hr₀ z) ∧
      ∀ (A : Type v) [MulAction (grp B U) A] [Finite A],
        EdgeFull (trv B U) (shiftStab hnd hr₀ z) A := by
  refine full_of_mul trv_one (trv_inv hB) trv_conj (N := rootGroup hB U r₀) hM.1 hM.2
    (Subgroup.inclusion (grp_mono inf_le_left)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k
    have h : Subgroup.inclusion (grp_mono inf_le_left) k • z = z := by
      rw [← mem_sgr_of_fix hnd]; exact k.2.2
    exact ⟨0, by rw [h, zero_smul, add_zero]⟩
  · rintro t ⟨b, hb, μ, h1⟩
    exact ⟨b, hb.1, μ, h1⟩
  · rintro n ⟨μ, h⟩
    exact ⟨μ, by rw [h, hz, mul_one]⟩
  · rintro n ⟨μ, h⟩
    exact ⟨r₀, hrU, μ, h⟩
  · rintro g _ n ⟨μ, h⟩
    refine ⟨μ, fun x => ?_⟩
    rw [mul_smul, mul_smul, h, smul_add, smul_inv_smul, smul_scalar, ← form g r₀, smul_inv_smul,
      fix_perp hnd g hr₀]
  · rintro g ⟨c, hc⟩
    have h1 : (T hB hrU c)⁻¹ * g ∈ sgr B U (U ⊓ LinearMap.ker (B z)) := by
      rw [mem_sgr_of_fix hnd, mul_smul, hc, inv_smul_eq_iff, T_smul, hz, mul_one]
    exact ⟨T hB hrU c, ⟨c, fun _ => rfl⟩, ⟨((T hB hrU c)⁻¹ * g : grp B U), ((T hB hrU c)⁻¹ * g).2.1, h1⟩,
      (mul_inv_cancel_left _ _).symm⟩
  · rintro s ⟨b, hb, μ, h1⟩ ⟨c, hc⟩
    by_cases h2 : μ * B b z = 0
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · refine Or.inl ⟨0, fun x => ?_⟩
        rw [h1, h3, zero_mul, zero_mul, zero_smul, zero_smul]
      · have h4 : b ∈ U ⊓ LinearMap.ker (B z) := ⟨hb, form_zero hB h3⟩
        refine Or.inr ⟨T hB h4 μ, T_mem hB h4 μ, grp_ext fun x => h1 x⟩
    · have h3 : b = ((μ * B b z)⁻¹ * c) • r₀ := by
        rw [h1, add_right_inj] at hc
        rw [mul_smul, ← hc, smul_smul, inv_mul_cancel₀ h2, one_smul]
      refine Or.inl ⟨μ * ((μ * B b z)⁻¹ * c) * ((μ * B b z)⁻¹ * c), fun x => ?_⟩
      generalize (μ * B b z)⁻¹ * c = d at h3
      rw [h1, h3, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
      congr 2; ring

/-- Every coset contains a transvection. -/
lemma shiftStab_coset (hB : B.IsAlt) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hrU : r₀ ∈ U)
    (hr₀ : ∀ u ∈ U, B r₀ u = 0) (hz : B r₀ z = 1) (k : grp B U) :
    ∃ s ∈ trv B U, ∃ h ∈ shiftStab hnd hr₀ z, s = h * k := by
  let w := k⁻¹ • z
  have hkw : k • w = z := smul_inv_smul k z
  have hw : w - z ∈ U := diff k⁻¹ z
  have key : ∀ s : grp B U, (∃ c : F, s • w = z + c • r₀) → ∃ h ∈ shiftStab hnd hr₀ z, s = h * k := by
    rintro s ⟨c, hc⟩
    exact ⟨s * k⁻¹, ⟨c, by rw [mul_smul]; exact hc⟩, by rw [inv_mul_cancel_right]⟩
  by_cases h : B w z = 0
  · obtain ⟨s, hs, h1⟩ := move_one hB (U := U) (u := w) (v := z + r₀)
      (by rw [add_sub_right_comm]; exact U.add_mem (by rw [← neg_sub]; exact U.neg_mem hw) hrU) (by
        have h2 : B w r₀ = -1 := by
          have h3 := hr₀ _ hw
          rw [map_sub, hz, sub_eq_zero] at h3
          rw [swap_form hB, h3]
        rw [map_add, h, h2, zero_add]; exact neg_ne_zero.2 one_ne_zero)
    exact ⟨s, hs, key s ⟨1, by rw [h1, one_smul]⟩⟩
  · obtain ⟨s, hs, h1⟩ := move_one hB (U := U) (u := w) (v := z)
      (by rw [← neg_sub]; exact U.neg_mem hw) h
    exact ⟨s, hs, key s ⟨0, by rw [h1, zero_smul, add_zero]⟩⟩

/-- **Subspaces with a radical.** -/
theorem good_of_rad (hB : B.IsAlt) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hrU : r₀ ∈ U) (h0 : r₀ ≠ 0)
    (hr₀ : ∀ u ∈ U, B r₀ u = 0) (ih : ∀ U' < U, Good.{v} B U') : Good.{v} B U := by
  have htop : NonDeg B ⊤ := fun x _ h => hnd x fun y => h y trivial
  have hlt : ∀ z, B r₀ z = 1 → U ⊓ LinearMap.ker (B z) < U := fun z hz =>
    lt_of_le_of_ne inf_le_left fun h => by
      have h1 : r₀ ∈ U ⊓ LinearMap.ker (B z) := h.ge hrU
      have h2 := form_zero hB h1.2
      rw [hz] at h2
      exact one_ne_zero h2
  have hgen : ∀ z, B r₀ z = 1 → Subgroup.closure (trv B U) = ⊤ := by
    intro z hz
    refine top_unique fun k _ => ?_
    obtain ⟨s, hs, h, hh, e⟩ := shiftStab_coset hB hnd hrU hr₀ hz k
    have : k = h⁻¹ * s := by rw [e, inv_mul_cancel_left]
    rw [this]
    exact mul_mem (inv_mem (Subgroup.closure_mono Set.inter_subset_left
      ((shiftStab_full hB hnd hrU hr₀ hz (ih _ (hlt z hz))).1 hh))) (Subgroup.subset_closure hs)
  obtain ⟨z₀, -, hz₀⟩ := exists_pair htop (Submodule.mem_top (x := r₀)) h0
  have hscale : ∀ z, B r₀ z ≠ 0 → B r₀ ((B r₀ z)⁻¹ • z) = 1 := fun z h => by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h]
  refine ⟨hgen _ (hscale z₀ hz₀), fun A _ _ _ x r hr hrx => ?_⟩
  obtain ⟨a, ha, μ, hra⟩ := id hr
  -- choose `z` such that `r` moves it by a multiple of `r₀`
  obtain ⟨z, hz, hrz⟩ : ∃ z, B r₀ z = 1 ∧ r ∈ shiftStab hnd hr₀ z := by
    by_cases h : ∃ z, B a z = 0 ∧ B r₀ z ≠ 0
    · obtain ⟨z, h1, h2⟩ := h
      refine ⟨_, hscale z h2, 0, ?_⟩
      rw [hra, map_smul, h1, smul_zero, mul_zero, zero_smul, zero_smul]
    · push Not at h
      obtain ⟨c, hc⟩ := mem_line htop (Submodule.mem_top (x := a)) (Submodule.mem_top (x := r₀))
        fun z _ => h z
      have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact h0 hc
      refine ⟨_, hscale z₀ hz₀, μ * B a ((B r₀ z₀)⁻¹ • z₀) * c⁻¹, ?_⟩
      rw [hra, hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  obtain ⟨h1, h2⟩ := shiftStab_full hB hnd hrU hr₀ hz (ih _ (hlt z hz))
  have h3 := tour_of_adjacent (K := ⊤) trv_one (trv_inv hB) trv_conj le_top h1 (h2 A) (x := x)
    (fun v _ w _ _ => by
      obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq (grp B U) v w
      obtain ⟨s, hs, h, hh, rfl⟩ := shiftStab_coset hB hnd hrU hr₀ hz k
      exact ⟨_, hs, trivial, ⟨h, hh⟩, by rw [mul_smul]; rfl⟩) hr hrz hrx
  rwa [orbit_top_eq] at h3

end Shifts.Symp
