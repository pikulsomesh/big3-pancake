import Straight.CountTwo
import Straight.SignedGraphic

/-! Independent signed triples for an odd degree (`PROOF_DRAFT.md`, sections 4 and 5, Lemmas 5, 6
and 8). -/

namespace Straight

universe u v

open Finset HardCase ExplodeSharp
open Classical

/-- **Lemma 8.** Triples on an even number of vertices, each with two vectors: the differences of its
vertices, with one more coordinate. Suppose that a normal form with constant 2 has only parts with one
vertex (Lemma 3), that a colouring whose rounded ranks are small has a colour that connects all
vertices (Lemma 4), and that the vectors span a space of dimension `|V|` (the triples are connected and
not balanced). Then `|V| / 2` of the triples are independent. -/
theorem signed_matching {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {x y z : T → V}
    (hτ : ∀ t, τ t = {x t, y t, z t}) (h3 : ∀ t, (τ t).card = 3) (hV : Even (Fintype.card V))
    (hnormal : ∀ N : Normal τ 2, Function.Injective N.π)
    (hcolour : ∀ p : T → T,
      ∑ c, 2 * ((Fintype.card V - classes (joinS τ {t | p t = c})) / 2) + 2 ≤ Fintype.card V →
      ∃ c, classes (joinS τ {t | p t = c}) = 1)
    {F : Type v} [Field F] [Infinite F] (s s' : T → F)
    (hspan : Fintype.card V ≤ Module.finrank F (Parity.pairSpan F
      (fun t => ((Graphic.edF F (x t) (y t), s t) : (V → F) × F))
      (fun t => ((Graphic.edF F (x t) (z t), s' t) : (V → F) × F)) Set.univ)) :
    ∃ S : Finset T, Parity.IsMatching F
      (fun t => ((Graphic.edF F (x t) (y t), s t) : (V → F) × F))
      (fun t => ((Graphic.edF F (x t) (z t), s' t) : (V → F) × F)) S ∧ 2 * S.card = Fintype.card V := by
  set a : T → (V → F) × F := fun t => (Graphic.edF F (x t) (y t), s t) with ha
  set b : T → (V → F) × F := fun t => (Graphic.edF F (x t) (z t), s' t) with hb
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · refine ⟨∅, (Parity.isMatching_iff _ _ _).2 ?_, by simp [h0]⟩
    have := Parity.finrank_pairSpan_le (F := F) a b ∅
    rw [card_empty] at this ⊢; omega
  let φ : (V → F) × F →ₗ[F] (V → F) := LinearMap.fst F (V → F) F
  have hφ : ∀ A : Set T, (Parity.pairSpan F a b A).map φ =
      Parity.pairSpan F (fun t => Graphic.edF F (x t) (y t)) (fun t => Graphic.edF F (x t) (z t)) A :=
    fun A => Parity.map_pairSpan φ a b A
  -- dimension of an image
  have hdim : ∀ X : Submodule F ((V → F) × F), Module.finrank F (X.map φ) +
      Module.finrank F ↥(X ⊓ LinearMap.ker φ) = Module.finrank F X := by
    intro X
    have h1 := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict X)
    rw [LinearMap.range_domRestrict] at h1
    have h2 : LinearMap.ker (φ.domRestrict X) = (X ⊓ LinearMap.ker φ).comap X.subtype := by
      ext v; simp [LinearMap.mem_ker]
    rw [h2, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h1
    exact h1
  obtain ⟨-, S, K, p, hS, hv⟩ := Parity.matroid_parity (F := F) a b
  refine ⟨S, hS, ?_⟩
  by_contra hne
  have hS' := (Parity.isMatching_iff _ _ _).1 hS
  -- the matching has at most `|V| / 2` triples
  have hle : 2 * S.card ≤ Fintype.card V := by
    rw [← hS', ← hdim, hφ, Graphic.pairSpan_eq]
    have h1 := Graphic.dim_Z (𝕜 := F) (Graphic.J x y z S)
    have h2 : 0 < Nat.card (Quotient (Graphic.J x y z S)) := by
      have : Nonempty V := Fintype.card_pos_iff.1 h0
      have : Nonempty (Quotient (Graphic.J x y z S)) := this.map (Quotient.mk _)
      exact Nat.card_pos
    have h3 : Module.finrank F (LinearMap.ker φ) ≤ 1 := by
      have h4 := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.2 LinearMap.fst_surjective, finrank_top, Module.finrank_prod,
        Module.finrank_self] at h4
      omega
    have h4 := Submodule.finrank_mono (inf_le_right : Parity.pairSpan F a b (S : Set T) ⊓ LinearMap.ker φ ≤ _)
    omega
  -- compare with the graphic value
  have hval : Module.finrank F (K ⊓ LinearMap.ker φ : Submodule F _) + Graphic.val x y z (K.map φ) p ≤
      Parity.value a b K p := by
    rw [← Signed.value_eq]
    unfold Parity.value
    have h1 := hdim K
    have h2 : ∀ c, (Module.finrank F ↥(K.map φ ⊔ Parity.pairSpan F (fun t => Graphic.edF F (x t) (y t))
        (fun t => Graphic.edF F (x t) (z t)) (p ⁻¹' {c})) - Module.finrank F (K.map φ)) / 2 ≤
        (Module.finrank F ↥(K ⊔ Parity.pairSpan F a b (p ⁻¹' {c})) - Module.finrank F K) / 2 := by
      intro c
      have h3 := hdim (K ⊔ Parity.pairSpan F a b (p ⁻¹' {c}))
      rw [Submodule.map_sup, hφ] at h3
      have h4 := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker φ)
        (le_sup_left : K ≤ K ⊔ Parity.pairSpan F a b (p ⁻¹' {c})))
      omega
    have := sum_le_sum fun c (_ : c ∈ (univ : Finset T)) => h2 c
    omega
  obtain ⟨u1, u2⟩ := Signed.unique hτ h3 hV h0 hnormal hcolour (K.map φ) p
  obtain ⟨m, hm⟩ := hV
  obtain ⟨hK, c, hc⟩ := u2 (by omega)
  have hK0 : K = ⊥ := by
    have h1 := hdim K
    rw [hK, finrank_bot] at h1
    exact Submodule.finrank_eq_zero.1 (by omega)
  have h1 : p ⁻¹' {c} = Set.univ := by ext t; simp [hc t]
  have h2 : Fintype.card V / 2 ≤ Parity.value a b K p := by
    unfold Parity.value
    refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c))
    rw [h1, hK0, finrank_bot, bot_sup_eq, Nat.sub_zero]
    exact Nat.div_le_div_right hspan
  omega

end Straight
