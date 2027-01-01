import Parallel.Density
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.GroupTheory.Coset.Card

/-! The matroid of a finite family of vectors, and a sparse set of edges that connects all lines. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Set Module

section Lin
variable {α K V : Type*} [Finite α] [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma finrank_span_image {v : α → V} {I : Set α} (h : LinearIndepOn K v I) :
    finrank K (Submodule.span K (v '' I)) = I.ncard := by
  classical
  have : Fintype (v '' I) := Fintype.ofFinite _
  rw [finrank_span_set_eq_card h.id_image, ← Set.ncard_eq_toFinset_card', h.injOn.ncard_image]

lemma mem_span_of_maximal {v : α → V} {I : Set α} (h : LinearIndepOn K v I) {e : α}
    (he : e ∉ I → ¬ LinearIndepOn K v (insert e I)) : v e ∈ Submodule.span K (v '' I) := by
  by_cases h1 : e ∈ I
  · exact Submodule.subset_span ⟨e, h1, rfl⟩
  · by_contra h2; exact he h1 (h.insert h2)

/-- The matroid of linearly independent subfamilies. -/
noncomputable def lin (K : Type*) {α V : Type*} [Finite α] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (v : α → V) : Matroid α :=
  (IndepMatroid.ofFinite (E := univ) (Set.toFinite _) (fun I => LinearIndepOn K v I)
    (linearIndepOn_empty K v) (fun _ _ h hIJ => h.mono hIJ) (by
      intro I J hI hJ hlt
      by_contra hcon
      push Not at hcon
      have h1 : Submodule.span K (v '' J) ≤ Submodule.span K (v '' I) := by
        rw [Submodule.span_le]
        rintro _ ⟨e, he, rfl⟩
        exact mem_span_of_maximal hI (hcon e he)
      have h2 := Submodule.finrank_mono h1
      rw [finrank_span_image hI, finrank_span_image hJ] at h2
      omega) (fun I _ => Set.subset_univ I)).matroid

variable (v : α → V)

lemma lin_E : (lin K v).E = univ := rfl

lemma lin_indep {I : Set α} : (lin K v).Indep I ↔ LinearIndepOn K v I := Iff.rfl

lemma lin_base_span {B : Set α} (hB : (lin K v).IsBase B) (g : α) :
    v g ∈ Submodule.span K (v '' B) :=
  mem_span_of_maximal ((lin_indep v).1 hB.indep) fun h1 h2 =>
    h1 (hB.mem_of_insert_indep ((lin_indep v).2 h2))

lemma lin_base_card {B : Set α} (hB : (lin K v).IsBase B) : B.ncard ≤ finrank K V := by
  rw [← finrank_span_image ((lin_indep v).1 hB.indep)]; exact Submodule.finrank_le _

lemma lin_eRk_le (σ : Equiv.Perm α) (e : V ≃ₗ[K] V) (h : ∀ g, v (σ g) = e (v g)) (A : Set α) :
    (lin K v).eRk A ≤ (lin K v).eRk (σ '' A) := by
  obtain ⟨I, hIA, hI, hc⟩ := (Matroid.le_eRk_iff (M := lin K v)).1 (le_refl ((lin K v).eRk A))
  refine (Matroid.le_eRk_iff).2 ⟨σ '' I, Set.image_mono hIA, ?_, ?_⟩
  · rw [lin_indep] at hI ⊢
    apply LinearIndepOn.image_of_comp
    have : v ∘ σ = e ∘ v := funext h
    rw [this]
    exact hI.map_injOn (e : V →ₗ[K] V) (e.injective.injOn)
  · rw [σ.injective.encard_image, hc]

lemma lin_eRk_image (σ : Equiv.Perm α) (e : V ≃ₗ[K] V) (h : ∀ g, v (σ g) = e (v g)) (A : Set α) :
    (lin K v).eRk (σ '' A) = (lin K v).eRk A := by
  apply le_antisymm _ (lin_eRk_le v σ e h A)
  have h1 := lin_eRk_le v σ⁻¹ e.symm (fun g => by
    rw [LinearEquiv.eq_symm_apply, ← h]; simp) (σ '' A)
  have h2 : (σ⁻¹ : Equiv.Perm α) '' (σ '' A) = A := by
    ext x; simp
  rwa [h2] at h1

end Lin

section Lines
variable {C : Type*} [Group C] [Finite C]

/-- The edge from the line of `g` to the line of `g * z`. -/
noncomputable def edge (r z : C) (g : C) : (C ⧸ Subgroup.zpowers r) → ℚ :=
  open Classical in Pi.single (g : C ⧸ Subgroup.zpowers r) 1 - Pi.single ((g * z : C) : C ⧸ Subgroup.zpowers r) 1

/-- **A sparse connecting set.** If every point has at most `Δ` neighbours and `2Δ` is at most the order of `r`,
there is a set `T` of pairwise nonadjacent points whose edges connect everything that all edges connect. -/
theorem exists_connecting (r z : C) {adj : C → C → Prop} (hs : ∀ x y, adj x y → adj y x)
    (hirr : ∀ x, ¬ adj x x) {Δ : ℕ} (hΔ : ∀ x, {y | adj x y}.ncard ≤ Δ) (hbig : 2 * Δ ≤ orderOf r) :
    ∃ T : Set C, Apart adj T ∧ ∀ U : Set C, (∀ g, g * r ∈ U ↔ g ∈ U) →
      (∀ g ∈ T, (g ∈ U ↔ g * z ∈ U)) → ∀ g, (g ∈ U ↔ g * z ∈ U) := by
  classical
  have : Fintype (C ⧸ Subgroup.zpowers r) := Fintype.ofFinite _
  set v := edge r z with hv
  have hinv : ∀ c g : C, v (Equiv.mulLeft c g) =
      LinearEquiv.funCongrLeft ℚ ℚ (MulAction.toPerm (c⁻¹ : C) : Equiv.Perm (C ⧸ Subgroup.zpowers r))
        (v g) := by
    intro c g
    funext q
    simp only [hv, edge, Equiv.coe_mulLeft, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      Pi.sub_apply, MulAction.toPerm_apply, Pi.single_apply]
    have key : ∀ h : C, (q = ((c * h : C) : C ⧸ Subgroup.zpowers r)) ↔
        c⁻¹ • q = (h : C ⧸ Subgroup.zpowers r) := fun h => by
      rw [inv_smul_eq_iff]; rfl
    simp only [mul_assoc, key]
  obtain ⟨T, hT, hA⟩ := exists_apart_base (lin ℚ v) (lin_E v) hs hirr hΔ
    (Set.range (fun c : C => Equiv.mulLeft c)) (fun x y => ⟨Equiv.mulLeft (y * x⁻¹), ⟨_, rfl⟩, by simp⟩)
    (by rintro _ ⟨c, rfl⟩ A; exact lin_eRk_image v _ _ (hinv c) A)
    (n := Nat.card (C ⧸ Subgroup.zpowers r)) (fun B hB => by
      have := lin_base_card v hB
      rwa [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at this)
    (by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers r), Nat.card_zpowers, mul_comm]
      exact Nat.mul_le_mul_left _ hbig)
  refine ⟨T, hA, fun U hU hcross g => ?_⟩
  have hUz : ∀ (k : ℤ) (g : C), g * r ^ k ∈ U ↔ g ∈ U := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => intro g; rw [zpow_add_one, ← mul_assoc, hU, ih]
    | pred i ih =>
      intro g
      rw [← ih g, ← hU (g * r ^ (-(i : ℤ) - 1)), mul_assoc, ← zpow_add_one]; simp
  set U' : Set (C ⧸ Subgroup.zpowers r) := (fun g : C => (g : C ⧸ Subgroup.zpowers r)) '' U with hU'
  have memU : ∀ g : C, (g : C ⧸ Subgroup.zpowers r) ∈ U' ↔ g ∈ U := by
    intro g
    constructor
    · rintro ⟨h, hh, h1⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h1)
      have : g = h * r ^ k := by rw [hk, mul_inv_cancel_left]
      rw [this, hUz]; exact hh
    · exact fun h => ⟨g, h, rfl⟩
  let φ : ((C ⧸ Subgroup.zpowers r) → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun u => ∑ q, if q ∈ U' then u q else 0
      map_add' := fun u w => by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : q ∈ U' <;> simp [h]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : q ∈ U' <;> simp [h] }
  have hφs : ∀ q : C ⧸ Subgroup.zpowers r, φ (Pi.single q 1) = if q ∈ U' then 1 else 0 := by
    intro q
    show (∑ q', if q' ∈ U' then (Pi.single q (1 : ℚ) : _ → ℚ) q' else 0) = _
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  have hφ : ∀ g, φ (v g) = (if g ∈ U then 1 else 0) - (if g * z ∈ U then 1 else 0) := by
    intro g
    have : v g = Pi.single (g : C ⧸ Subgroup.zpowers r) 1 -
        Pi.single ((g * z : C) : C ⧸ Subgroup.zpowers r) 1 := by
      simp only [hv, edge]
    rw [this, map_sub, hφs, hφs]; simp only [memU]
  have h0 : Submodule.span ℚ (v '' T) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
    have := hcross g hg
    by_cases h : g ∈ U
    · simp [h, this.1 h]
    · simp [h, mt this.2 h]
  have h1 : φ (v g) = 0 := h0 (lin_base_span v hT g)
  rw [hφ] at h1
  by_cases h : g ∈ U <;> by_cases h' : g * z ∈ U <;> simp [h, h'] at h1 ⊢

end Lines

end Parallel
