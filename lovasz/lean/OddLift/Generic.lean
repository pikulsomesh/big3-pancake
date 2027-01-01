import OddLift.Descend

/-! Weights that work for finitely many spaces of functions at the same time. -/

open Finset
open Classical

set_option linter.unusedSectionVars false

namespace Straight

namespace Sys

variable {E : Type*} [Fintype E] [DecidableEq E] {Y : Sys E} {F : Type*} [Field F] [CharP F 2]

/-- The weight `p` on `O`. -/
noncomputable def on' (w : E → F × F) (O : E → Prop) (p : F × F) (x : E) : F × F := if O x then p else w x

/-- **One weight at a time.** If no function of `W` other than zero respects the weights `w`, and `w` is
constant on `O`, then the same is true for all but finitely many weights `(1, s)` on `O`. -/
lemma line (W : Submodule F (E → F)) {w : E → F × F} {O : E → Prop} {p : F × F} (hO : ∀ x, O x → w x = p)
    (h : ∀ f ∈ W, Y.Sol w (fun _ => True) f → f = 0) :
    {s : F | ¬ ∀ f ∈ W, Y.Sol (on' w O (1, s)) (fun _ => True) f → f = 0}.Finite := by
  have h2 := two_F (F := F)
  let U : Submodule F (E → F) := W ⊓ Y.sol w fun x => ¬ O x
  let A : U →ₗ[F] (E → F) :=
    { toFun := fun f x => if Y.Fr x ∧ O x then f.1 x + f.1 (Y.α x) else 0
      map_add' := fun f g => by
        ext x; simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun k f => by
        ext x
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let B : U →ₗ[F] (E → F) :=
    { toFun := fun f x => if Y.Fr x ∧ O x then f.1 (Y.b x) + f.1 (Y.α (Y.β x)) else 0
      map_add' := fun f g => by
        ext x; simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun k f => by
        ext x
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let Φ : U →ₗ[F] (E → F) := p.1 • A + p.2 • B
  have hΦ : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    refine Subtype.ext (h f.1 f.2.1 ?_)
    have hs : Y.Sol w (fun x => ¬ O x) f.1 := f.2.2
    refine ⟨hs.lk, hs.out, hs.sum, fun x hx _ => ?_⟩
    by_cases hx' : O x
    · have h3 := congrFun hf x
      change p.1 * (if Y.Fr x ∧ O x then f.1 x + f.1 (Y.α x) else 0) +
        p.2 * (if Y.Fr x ∧ O x then f.1 (Y.b x) + f.1 (Y.α (Y.β x)) else 0) = 0 at h3
      simp only [hx, hx', and_self, ite_true] at h3
      rw [hO x hx']
      linear_combination h3 - p.2 * (f.1 (Y.b x) + f.1 (Y.α (Y.β x))) * h2
    · exact hs.eq x hx hx'
  obtain ⟨R, hR⟩ := Φ.exists_leftInverse_of_injective hΦ
  have hR' : ∀ f, R (Φ f) = f := fun f => by
    have := LinearMap.congr_fun hR f
    simpa using this
  have e1 := Module.End.finite_hasEigenvalue (R ∘ₗ A : Module.End F U)
  have e2 := Module.End.finite_hasEigenvalue (R ∘ₗ B : Module.End F U)
  refine ((e1.image fun c => c * p.2).union (e2.image fun c => (c⁻¹ - p.2) / p.1)).subset ?_
  intro s hs
  simp only [Set.mem_ofPred_eq, not_forall] at hs
  obtain ⟨f, hfW, hf, hf0⟩ := hs
  have hfU : f ∈ U := ⟨hfW, hf.congr fun x _ hx => ⟨trivial, by simp [on', hx]⟩⟩
  let f' : U := ⟨f, hfU⟩
  have f0 : f' ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  have hAB : A f' = s • B f' := by
    ext x
    change (if Y.Fr x ∧ O x then f x + f (Y.α x) else 0) =
      s * (if Y.Fr x ∧ O x then f (Y.b x) + f (Y.α (Y.β x)) else 0)
    by_cases hx : Y.Fr x ∧ O x
    · have h3 := hf.eq x hx.1 trivial
      simp only [on', hx.2, ite_true, one_mul] at h3
      simp only [hx, and_self, ite_true, h3]
    · simp only [hx, ite_false, mul_zero]
  have hΦf : Φ f' = (p.1 * s + p.2) • B f' := by
    change p.1 • A f' + p.2 • B f' = _
    rw [hAB, smul_smul, add_smul]
  have hf' := hR' f'
  by_cases hp : p.1 = 0
  · left
    have hΦB : Φ f' = p.2 • B f' := by rw [hΦf, hp, zero_mul, zero_add]
    have hp2 : p.2 ≠ 0 := fun h3 => f0 (by rw [← hf', hΦB, h3, zero_smul, map_zero])
    refine ⟨s / p.2, ?_, by field_simp⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := f') (Module.End.hasEigenvector_iff.2 ⟨?_, f0⟩)
    rw [Module.End.mem_eigenspace_iff]
    change R (A f') = _
    have e : A f' = (s / p.2) • Φ f' := by
      rw [hAB, hΦB, smul_smul]; congr 1; field_simp
    rw [e, map_smul, hf']
  · right
    have hk : p.1 * s + p.2 ≠ 0 := fun h3 => f0 (by rw [← hf', hΦf, h3, zero_smul, map_zero])
    refine ⟨(p.1 * s + p.2)⁻¹, ?_, by field_simp; ring⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := f') (Module.End.hasEigenvector_iff.2 ⟨?_, f0⟩)
    rw [Module.End.mem_eigenspace_iff]
    change R (B f') = _
    have e : B f' = (p.1 * s + p.2)⁻¹ • Φ f' := by
      rw [hΦf, smul_smul, inv_mul_cancel₀ hk, one_smul]
    rw [e, map_smul, hf']

/-- **Common weights.** The weights depend only on the class `κ x` of a vertex. If for each of finitely many
spaces `W i` some weights leave only the function zero, then there are weights `(1, l)` that do this for all
spaces at the same time. -/
lemma generic [Infinite F] {H ι : Type*} [Fintype H] [Finite ι] (κ : E → H) (W : ι → Submodule F (E → F))
    (p : ι → H → F × F) (h : ∀ i, ∀ f ∈ W i, Y.Sol (fun x => p i (κ x)) (fun _ => True) f → f = 0) :
    ∃ l : H → F, ∀ i, ∀ f ∈ W i, Y.Sol (fun x => (1, l (κ x))) (fun _ => True) f → f = 0 := by
  suffices key : ∀ R : Finset H, ∃ l : H → F, ∀ i, ∀ f ∈ W i,
      Y.Sol (fun x => if κ x ∈ R then (1, l (κ x)) else p i (κ x)) (fun _ => True) f → f = 0 by
    obtain ⟨l, hl⟩ := key univ
    exact ⟨l, fun i f hf hs => hl i f hf (by simpa using hs)⟩
  intro R
  induction R using Finset.induction_on with
  | empty => exact ⟨0, fun i f hf hs => h i f hf (by simpa using hs)⟩
  | insert t R ht ih =>
    obtain ⟨l, hl⟩ := ih
    have hfin := Set.finite_iUnion fun i => line (Y := Y) (W i)
      (w := fun x => if κ x ∈ R then (1, l (κ x)) else p i (κ x)) (O := fun x => κ x = t) (p := p i t)
      (fun x hx => by simp only [hx, ht, ite_false]) (hl i)
    obtain ⟨s, hs⟩ := hfin.exists_notMem
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hs
    refine ⟨Function.update l t s, fun i f hf hsol => hs i f hf ?_⟩
    refine hsol.congr fun x _ _ => ⟨trivial, ?_⟩
    by_cases hx : κ x = t
    · simp [on', hx]
    · simp [on', hx, mem_insert]

end Sys

end Straight
