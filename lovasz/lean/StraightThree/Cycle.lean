import StraightThree.Groups
import StraightOdd.Cycle

/-! Three hexagons at every point, in a bipartite graph: a state with one circle
(`STRAIGHT_THREE.md`, section 4). This is `StraightOdd/Cycle.lean` with the system `Sys3`. -/

namespace StraightThree

universe u

open Finset HardCase ExplodeSharp Straight
open Classical

set_option linter.unusedSectionVars false

variable {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {cr : E → Prop}
  {Γ : Type*} [Group Γ] [MulAction Γ Q] {P₀ : Q}

section
variable (H : PS Z pt 3) (S : Symm Z pt cr 3 Γ)
include H S

/-- The signed vectors of the free hexagons span a space of dimension `|V|`. -/
lemma signed_span (ha' : Apart Z pt P₀) {δ : Q → ZMod 2}
    (hδ : ∀ p q, Pr Z pt P₀ p q → δ p + δ q = 1) {h0 : ∀ t : TT Z pt P₀, pt t.fl ≠ P₀}
    {h1 : ∀ t : TT Z pt P₀, pt (Z.α t.fl) ≠ P₀} {h2 : ∀ t : TT Z pt P₀, pt (Z.β t.fl) ≠ P₀}
    (htv : ∀ t, tv t = {vt (Z := Z) (pt := pt) (h0 t), vt (h1 t), vt (h2 t)}) :
    Fintype.card (VV Z pt P₀) ≤ Module.finrank 𝔽₂ (Parity.pairSpan 𝔽₂
      (fun t => ((Graphic.edF 𝔽₂ (vt (Z := Z) (pt := pt) (h0 t)) (vt (h1 t)),
        algebraMap (ZMod 2) 𝔽₂ (δ (pt t.fl) + δ (pt (Z.α t.fl)))) : (VV Z pt P₀ → 𝔽₂) × 𝔽₂))
      (fun t => ((Graphic.edF 𝔽₂ (vt (Z := Z) (pt := pt) (h0 t)) (vt (h2 t)),
        algebraMap (ZMod 2) 𝔽₂ (δ (pt t.fl) + δ (pt (Z.β t.fl)))) : (VV Z pt P₀ → 𝔽₂) × 𝔽₂))
      Set.univ) := by
  refine span_ge _ fun m κ hm => ?_
  have ha : ∀ t, m (vt (h0 t)) - m (vt (h1 t)) +
      algebraMap (ZMod 2) 𝔽₂ (δ (pt t.fl) + δ (pt (Z.α t.fl))) * κ = 0 := fun t => by
    rw [← ed_sum]; exact hm _ (Parity.left_mem _ _ (Set.mem_univ t))
  have hb : ∀ t, m (vt (h0 t)) - m (vt (h2 t)) +
      algebraMap (ZMod 2) 𝔽₂ (δ (pt t.fl) + δ (pt (Z.β t.fl))) * κ = 0 := fun t => by
    rw [← ed_sum]; exact hm _ (Parity.right_mem _ _ (Set.mem_univ t))
  have hκ : κ = 0 := by
    by_contra hκ
    obtain ⟨l, hl⟩ := exists_coord
    have hdiv : ∀ (a b : 𝔽₂) (c : ZMod 2), a - b + algebraMap (ZMod 2) 𝔽₂ c * κ = 0 →
        l (b / κ) = l (a / κ) + c := by
      intro a b c h
      have h3 : b / κ = a / κ + algebraMap (ZMod 2) 𝔽₂ c := by
        field_simp
        linear_combination -h
      rw [h3, map_add, hl]
    have h2z : ∀ a b c : ZMod 2, a + (b + c) + c = a + b := by decide
    refine not_balanced H S (P₀ := P₀) (by omega)
      (fun p => if hp : p ≠ P₀ then l (m (vt hp) / κ) + δ p else 0) (fun x hx => ?_) fun p q hpq => ?_
    · have e0 := h0 ⟨x, hx⟩
      have e1 := h1 ⟨x, hx⟩
      have e2 := h2 ⟨x, hx⟩
      have k1 := hdiv _ _ _ (ha ⟨x, hx⟩)
      have k2 := hdiv _ _ _ (hb ⟨x, hx⟩)
      dsimp only at e0 e1 e2 k1 k2 ⊢
      rw [dite_eq_left e0, dite_eq_left e1, dite_eq_left e2, k1, k2, h2z, h2z]
      exact ⟨rfl, rfl⟩
    · have e1 := (hpq.ne H).2
      have e2 := ((hpq.symm H).ne H).2
      have hv : vt (Z := Z) (pt := pt) e2 = vt e1 := V_eq H (mem_vt _) (mem_cls.2 (Or.inr hpq))
      rw [dite_eq_left e1, dite_eq_left e2, hv]
      have h3 := hδ p q hpq
      generalize l (m (vt e1) / κ) = a at h3 ⊢
      generalize δ p = b at h3 ⊢
      generalize δ q = c at h3 ⊢
      revert a b c; decide
  refine ⟨hκ, ?_⟩
  have hcl := conn_rep (toSys3 H S ha')
  have hsubs := (Nat.card_eq_one_iff_unique.1 hcl).1
  have hle : joinS (tv (Z := Z) (pt := pt) (P₀ := P₀)) Set.univ ≤ Setoid.ker m := by
    refine Setoid.eqvGen_le ?_
    rintro A B ⟨t, -, hA, hB⟩
    have e1 : m (vt (h1 t)) = m (vt (h0 t)) := by
      have := ha t; rw [hκ, mul_zero, add_zero] at this; exact (sub_eq_zero.1 this).symm
    have e2 : m (vt (h2 t)) = m (vt (h0 t)) := by
      have := hb t; rw [hκ, mul_zero, add_zero] at this; exact (sub_eq_zero.1 this).symm
    have e3 : ∀ C ∈ tv t, m C = m (vt (h0 t)) := by
      intro C hC
      rw [htv, mem_insert, mem_insert, mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      exacts [rfl, e1, e2]
    exact (e3 A hA).trans (e3 B hB).symm
  exact fun v w => hle (Quotient.exact (Subsingleton.elim (Quotient.mk _ v) (Quotient.mk _ w)))

end

section
variable (H : PS Z pt 3) (S : Symm Z pt (fun _ => True) 3 Γ)
include H S

/-- **Three hexagons at every point, in a bipartite graph.** The links of the point `P₀` are left out;
some matchings of the free hexagons leave one circle. -/
theorem oc_three {P₀ : Q} (ha : Apart Z pt P₀)
    (hv : Even (Fintype.card Q)) {χ : E → ZMod 2}
    (χτ : ∀ x, χ (Z.τ x) = χ x + 1) (χα : ∀ x, χ (Z.α x) = χ x + 1) (χβ : ∀ x, χ (Z.β x) = χ x + 1) :
    ∃ st, (H.good (cr := fun _ => True) S.crα S.crβ P₀).sys.Inv st ∧
      (H.good (cr := fun _ => True) S.crα S.crβ P₀).sys.OC (fun x => pt x = P₀) st ∧
      ∀ x, Z.Free (fun x => pt x = P₀) x → st x ≠ 2 := by
  have W := H.good (cr := fun _ => True) S.crα S.crβ P₀
  obtain ⟨δ, hδ0, hδ⟩ := exists_sign H P₀
  choose h0 h1 h2 htv using fun t => H.tv_eq (P₀ := P₀) t
  have sys := toSys3 H S ha
  have hcardV := card_V H (P₀ := P₀)
  have hN : Even (Fintype.card (VV Z pt P₀)) := by
    rw [Nat.even_iff] at hv ⊢; omega
  have hne : Nonempty (VV Z pt P₀) := by
    have h3 := sum_two H (P₀ := P₀)
    obtain ⟨A, -⟩ := card_pos.1 (by rw [h3]; omega :
      0 < (univ.filter fun A : VV Z pt P₀ => ww A = 2).card)
    exact ⟨A⟩
  obtain ⟨T, hT, hcard⟩ := signed_matching htv (tv_card H) hN
    (fun N => normal_rep sys N) (fun p hp => colour_rep sys p hp)
    (F := 𝔽₂) _ _ (signed_span H S ha hδ htv)
  refine H.oc_of_indep W (χ := χ) (S := T) (conn_of_signed htv _ _ hT hcard hne) fun R hR => ?_
  have z2 : ∀ a b : ZMod 2, a + b = 1 → b = a + 1 := by decide
  have z3 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
  have hsub : ∀ a b : 𝔽₂, a - b = a + b := fun a b => CharTwo.sub_eq_add a b
  -- the signs are a test function
  have htest : W.sys.Test χ 1 fun x => δ (pt x) := by
    refine ⟨fun x => ?_, fun x => ?_, fun x _ => ?_⟩
    · change δ (pt (Z.τ x)) + 1 * χ (Z.τ x) = _
      rw [H.pτ, χτ]; ring
    · change δ (pt (Z.base (fun x => pt x = P₀) (fun _ => True) x)) +
        1 * χ (Z.base (fun x => pt x = P₀) (fun _ => True) x) = _
      have ho : δ (pt (Z.o x)) + 1 * χ (Z.o x) = δ (pt x) + 1 * χ x + 1 := by
        have : χ (Z.o x) = χ x + 1 := by rw [Hexes.o, χα, χβ, χα, z3]
        rw [H.po, this]; ring
      by_cases k1 : pt x = P₀
      · rw [Hexes.base_P (P := fun x => pt x = P₀) k1]; exact ho
      by_cases k2 : pt (Z.α x) = P₀
      · have k3 := hδ _ _ (H.base_pr W (x := x) (Or.inl k2))
        rw [z2 _ _ k3, W.base_α k2 trivial, χβ, χα, z3]; ring
      by_cases k3 : pt (Z.β x) = P₀
      · have k4 := hδ _ _ (H.base_pr W (x := x) (Or.inr k3))
        rw [z2 _ _ k4, W.base_β k3 trivial, χα, χβ, z3]; ring
      · rw [Hexes.base_free (P := fun x => pt x = P₀) k1 k2 k3]; exact ho
    · change 1 * χ (Z.α x) = _ ∧ 1 * χ (Z.β x) = _
      rw [χα, χβ]; constructor <;> ring
  have hind : ∀ (A : VV Z pt P₀) (p : Q) (hp : p ≠ P₀),
      (Pi.single (vt (Z := Z) (pt := pt) hp) 1 : VV Z pt P₀ → 𝔽₂) A =
        algebraMap (ZMod 2) 𝔽₂ (if p ∈ A.1 then 1 else 0) := by
    intro A p hp
    rw [single_vt H]; split_ifs <;> simp
  refine indep_of_matching (algebraMap (ZMod 2) 𝔽₂) hT (fun _ _ _ _ h => TT.ext h)
    (K := Option (VV Z pt P₀))
    (fun k => k.elim (LinearMap.snd 𝔽₂ (VV Z pt P₀ → 𝔽₂) 𝔽₂) fun A =>
      (LinearMap.proj A : (VV Z pt P₀ → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) ∘ₗ LinearMap.fst 𝔽₂ (VV Z pt P₀ → 𝔽₂) 𝔽₂)
    (fun u hu => Prod.ext (funext fun A => hu (some A)) (hu none))
    (fun k x => k.elim (δ (pt x)) fun A => if pt x ∈ A.1 then 1 else 0)
    (fun k => k.elim 1 fun _ => 0) ?_ ?_ ?_ hR
  · rintro (_ | A)
    exacts [htest, H.test_V W χ A]
  · rintro t - (_ | A)
    · rfl
    · change Graphic.edF 𝔽₂ (vt (Z := Z) (pt := pt) (h0 t)) (vt (h1 t)) A = _
      rw [Graphic.edF, Pi.sub_apply, hind, hind, hsub, ← map_add]; rfl
  · rintro t - (_ | A)
    · rfl
    · change Graphic.edF 𝔽₂ (vt (Z := Z) (pt := pt) (h0 t)) (vt (h2 t)) A = _
      rw [Graphic.edF, Pi.sub_apply, hind, hind, hsub, ← map_add]; rfl

end

end StraightThree
