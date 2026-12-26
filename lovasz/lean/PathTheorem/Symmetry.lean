import PathTheorem.Core

/-! The core and the blocks are preserved by every symmetry of the pairs. -/

open Module

namespace PathTheorem

open Parity

universe u v
variable {F : Type v} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type u} [AddCommGroup W] [Module F W]

/-- `σ` carries pair `i` to pair `e i`. -/
structure Sym (α β : ι → Dual F W) (e : ι ≃ ι) (σ : W ≃ₗ[F] W) : Prop where
  left : ∀ i f, α (e i) (σ f) = α i f
  right : ∀ i f, β (e i) (σ f) = β i f

namespace Sym
variable {α β : ι → Dual F W} {e : ι ≃ ι} {σ : W ≃ₗ[F] W} (H : Sym α β e σ)
include H

omit [Fintype ι] [DecidableEq ι] in
lemma bf_eq (i : ι) (f g : W) : bf α β (e i) (σ f) (σ g) = bf α β i f g := by
  simp only [bf, H.left, H.right]

omit [DecidableEq ι] in
lemma form_eq (t : ι → F) (f g : W) :
    form α β (t ∘ e.symm) (σ f) (σ g) = form α β t f g := by
  rw [form_apply, form_apply, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [H.bf_eq]; simp

omit [DecidableEq ι] in
lemma form_zero (t : ι → F) (f : W) : form α β (t ∘ e.symm) (σ f) = 0 ↔ form α β t f = 0 := by
  constructor
  · intro h; ext g; rw [← H.form_eq, h]; rfl
  · intro h; ext g
    obtain ⟨g, rfl⟩ := σ.surjective g
    rw [H.form_eq, h]; rfl

omit [DecidableEq ι] in
lemma ker_eq (t : ι → F) : finrank F (LinearMap.ker (form α β (t ∘ e.symm)))
    = finrank F (LinearMap.ker (form α β t)) := by
  have : LinearMap.ker (form α β (t ∘ e.symm)) = (LinearMap.ker (form α β t)).map σ.toLinearMap := by
    ext g
    obtain ⟨g, rfl⟩ := σ.surjective g
    rw [LinearMap.mem_ker, H.form_zero, Submodule.mem_map]
    constructor
    · exact fun h => ⟨g, h, rfl⟩
    · rintro ⟨g', h, h'⟩
      rw [← σ.injective h']; exact h
  rw [this]
  exact LinearEquiv.finrank_map_eq σ _

omit [DecidableEq ι] in
lemma opt {t : ι → F} (ht : Opt α β t) : Opt α β (t ∘ e.symm) := fun t' => by
  have h := H.ker_eq (t' ∘ e)
  rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id] at h
  rw [H.ker_eq, h]; exact ht _

omit [DecidableEq ι] in
lemma core_mem {m : Dual F W} (hm : m ∈ core α β) : m.comp σ.toLinearMap ∈ core α β :=
  fun t ht f hf => hm _ (H.opt ht) _ ((H.form_zero t f).2 hf)

lemma adj {t : ι → F} {i j : ι} (h : Adj α β t i j) : Adj α β (t ∘ e.symm) (e i) (e j) := by
  obtain ⟨ht, s, hs, f, f', h1, h2, h3⟩ := h
  have heq : t ∘ e.symm + Pi.single (e j) s = (t + Pi.single j s) ∘ e.symm := by
    funext i
    simp only [Pi.add_apply, Function.comp_apply, Pi.single_apply, e.symm_apply_eq]
  exact ⟨H.opt ht, s, heq ▸ H.opt hs, σ f, σ f', (H.form_zero _ _).2 h1,
    heq ▸ (H.form_zero _ _).2 h2, by rwa [H.bf_eq]⟩

lemma rel {i j : ι} (h : Rel α β i j) : Rel α β (e i) (e j) := by
  induction h with
  | rel i j h => obtain ⟨t, h⟩ := h; exact .rel _ _ ⟨_, H.adj h⟩
  | refl i => exact .refl _
  | symm i j _ ih => exact .symm _ _ ih
  | trans i j k _ _ h1 h2 => exact .trans _ _ _ h1 h2

omit [DecidableEq ι] in
lemma sub_mem {f : W} (hf : f ∈ sub α β) : σ f ∈ sub α β := by
  rw [sub, Submodule.mem_dualCoannihilator] at hf ⊢
  exact fun m hm => hf _ (H.core_mem hm)

omit [DecidableEq ι] in
/-- The symmetry on the restricted pairs. -/
lemma exists_res [FiniteDimensional F W] : ∃ σ', Sym (res α β α) (res α β β) e σ' := by
  have h : (sub α β).map σ.toLinearMap = sub α β := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq σ _)
    rintro _ ⟨f, hf, rfl⟩
    exact H.sub_mem hf
  exact ⟨σ.ofSubmodules _ _ h, fun i f => H.left i f.1, fun i f => H.right i f.1⟩

end Sym

/-- Two functions that identify the same elements have images of the same size. -/
lemma card_image_le' {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z] (S : Finset X) (f : X → Y)
    (g : X → Z) (h : ∀ i j, g i = g j → f i = f j) : (S.image f).card ≤ (S.image g).card := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨x⟩ := hX
    have h1 : f = Function.extend g f (fun _ => f x) ∘ g := by
      funext i
      exact (Function.FactorsThrough.extend_apply (f := g) (g := f) (fun _ _ h' => h _ _ h') _ i).symm
    rw [h1, ← Finset.image_image]
    exact Finset.card_image_le
  · have : S = ∅ := Finset.eq_empty_of_forall_notMem fun x => (hX ⟨x⟩).elim
    simp [this]

end PathTheorem
