import Pgl2.Ball
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.Basic

/-! Theorems A and B of `lovasz/pgl2/PGL2.md`, for groups with an injective homomorphism to `PGL(2, F)`. -/

namespace Pgl2

universe u v

open HardCase FaceAny LargeOdd PathTheorem
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

open scoped MatrixGroups

variable {F : Type v} [Field F]

/-- conjugation -/
noncomputable def conjGL (F : Type v) [Field F] : GL (Fin 2) F →* (Mat F ≃ₐ[F] Mat F) :=
  (MulSemiringAction.toAlgAut (ConjAct (Mat F)ˣ) F (Mat F)).comp ConjAct.toConjAct.toMonoidHom

lemma conjGL_apply (g : GL (Fin 2) F) (X : Mat F) :
    conjGL F g X = (g : Mat F) * X * ((g⁻¹ : GL (Fin 2) F) : Mat F) := rfl

lemma conjGL_scalar : (conjGL F).comp (Matrix.GeneralLinearGroup.scalar (Fin 2)) = 1 := by
  ext1 r
  refine AlgEquiv.ext fun X => ?_
  rw [MonoidHom.comp_apply, conjGL_apply, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.GeneralLinearGroup.coe_scalar]
  ext i j
  have h0 : (r : F) ≠ 0 := r.ne_zero
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  field_simp

/-- conjugation by elements of `PGL(2, F)` -/
noncomputable def conjPGL (F : Type v) [Field F] : PGL(2, F) →* (Mat F ≃ₐ[F] Mat F) :=
  Matrix.ProjGenLinGroup.lift (conjGL F) conjGL_scalar

lemma conj_of_pgl {G : Type u} [Group G] (h2 : (2 : F) ≠ 0) (f : G →* PGL(2, F)) (hf : Function.Injective f) :
    Conj ((conjPGL F).comp f) where
  two := h2
  inner g := by
    obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (f g)
    refine ⟨A, A.isUnit, fun X => ?_⟩
    rw [MonoidHom.comp_apply, ← hA]
    change conjGL F A X * _ = _
    rw [conjGL_apply, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  faith g h := by
    obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (f g)
    rw [MonoidHom.comp_apply, ← hA] at h
    refine hf ?_
    rw [map_one, ← hA, Matrix.ProjGenLinGroup.mk_eq_one, Subgroup.mem_center_iff]
    intro B
    have h1 : conjGL F A B = B := by
      have : conjGL F A = 1 := h
      rw [this]; rfl
    rw [conjGL_apply] at h1
    ext1
    rw [Units.val_mul, Units.val_mul]
    nth_rewrite 1 [← h1]
    rw [mul_assoc _ _ (A : Mat F), ← Units.val_mul A⁻¹ A, inv_mul_cancel, Units.val_one, mul_one]

/-- `|PGL(2, q)| ≤ q³` -/
lemma card_pgl [Fintype F] : Nat.card PGL(2, F) ≤ Fintype.card F ^ 3 := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (GL (Fin 2) F))
  have h3 := Matrix.card_GL_field (𝔽 := F) 2
  have h4 : Nat.card (Subgroup.center (GL (Fin 2) F)) = Fintype.card F - 1 := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, ← Fintype.card_units, ← Nat.card_eq_fintype_card]
    refine (Nat.card_congr (MonoidHom.ofInjective (f := Matrix.GeneralLinearGroup.scalar (Fin 2)) ?_).toEquiv).symm
    intro x y h
    have := congrFun (congrFun (congrArg (fun g : GL (Fin 2) F => (g : Mat F)) h) 0) 0
    simpa [Units.ext_iff] using this
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  change Nat.card (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)) ≤ _
  rw [h3, h4, Fin.prod_univ_two] at h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hq
  rw [hk] at h1 ⊢
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h1
  set N := Nat.card (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))
  have e1 : (1 + k + 1) ^ 2 - 1 = (k + 1) * (k + 3) := by
    rw [show (1 + k + 1) ^ 2 = (k + 1) * (k + 3) + 1 by ring, Nat.add_sub_cancel]
  have e2 : (1 + k + 1) ^ 2 - (1 + k + 1) = (k + 2) * (k + 1) := by
    rw [show (1 + k + 1) ^ 2 = (k + 2) * (k + 1) + (1 + k + 1) by ring, Nat.add_sub_cancel]
  rw [e1, e2, show 1 + k + 1 - 1 = k + 1 by omega] at h1
  have h5 : N = (k + 1) * (k + 3) * (k + 2) :=
    Nat.eq_of_mul_eq_mul_right (show 0 < k + 1 by omega) (by rw [← h1]; ring)
  rw [h5]; nlinarith

section
variable {G : Type u} [Group G] [Fintype G]

omit [Fintype G] in
/-- the hypotheses for a group inside `PGL(2, F)` -/
lemma sys_of_pgl (h2 : (2 : F) ≠ 0) (f : G →* PGL(2, F)) (hf : Function.Injective f) {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm : 3 ≤ orderOf (b * c)) : ∃ χ M, Sys ((conjPGL F).comp f) a b c χ M := by
  have I := invs_of_order ha hb hc hab hac hbc
  have R := conj_of_pgl h2 f hf
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  obtain ⟨M, hM⟩ := R.inner (b * c)
  refine ⟨χ, M, ⟨I, braid_of_pow I h3, hgen, xa, xb, xc⟩, R, hfree, hM, fun h => ?_⟩
  have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one ((sq (b * c)).trans h))
  omega

/-- **Theorem A** of `lovasz/pgl2/PGL2.md`. Let `G` be a finite group inside `PGL(2, F)`, `F` a field of
characteristic other than `2`, generated by distinct involutions `a, b, c` with `(ab)³ = 1`, `|bc| ≥ 3` and
`D ∩ aDa = 1`, `D = ⟨b, c⟩`, and let the Cayley graph be bipartite. Then the `2k` points of the loop
`(abac)ᵏ`, `k = |abac|`, are different, and every point has at most four neighbours on the loop. -/
theorem loop_points (h2 : (2 : F) ≠ 0) (f : G →* PGL(2, F)) (hf : Function.Injective f) (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm : 3 ≤ orderOf (b * c)) :
    (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (a * b * a * c) ∧
      ∀ p, {q | q ∈ loopPoints a b c (Subgroup.closure {b, c}) ∧
        (pointGraph a (Subgroup.closure {b, c})).Adj p q}.ncard ≤ 4 := by
  obtain ⟨χ, M, S⟩ := sys_of_pgl h2 f hf ha hb hc hab hac hbc hgen h3 hbip hfree hm
  exact ⟨S.distinct, S.near_le_four⟩

/-- **Lemma 2** of `PGL2.md`: at least `m²` points have distance at most `2` from a point, `m = |bc|`. -/
theorem sq_le_ball (h2 : (2 : F) ≠ 0) (f : G →* PGL(2, F)) (hf : Function.Injective f) (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm : 3 ≤ orderOf (b * c)) :
    orderOf (b * c) ^ 2 ≤
      {p | (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤ 2}.ncard := by
  obtain ⟨χ, M, S⟩ := sys_of_pgl h2 f hf ha hb hc hab hac hbc hgen h3 hbip hfree hm
  rw [ball_ncard]
  exact S.ball_two

/-- A group in `PGL(2, F)` as in Theorem A has a Hamilton cycle if `8` times the sum of the distances of the
points from one point is at most `m` times the number of points. -/
theorem hamilton_cycle_of_distance [DecidableEq G] (h2 : (2 : F) ≠ 0) (f : G →* PGL(2, F))
    (hf : Function.Injective f) (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm : 12 ≤ orderOf (b * c))
    (hdist : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite →
      8 * ∑ p, (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤
        orderOf (b * c) * Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  · obtain ⟨h1, h4⟩ := loop_points h2 f hf a b c ha hb hc hab hac hbc hgen h3 hbip hfree (by omega)
    exact hamilton_cycle_of_average a b c ha hb hc hab hac hbc hgen h3 hfree (Or.inr h1) (by omega) 4 (by omega)
      h4 (hdist hbip)
  · exact hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip

/-- **Theorem B** of `lovasz/pgl2/PGL2.md`. Let `q` be odd, and let `G` be a finite group inside `PGL(2, q)`,
generated by distinct involutions `a, b, c` with `(ab)³ = 1` and `D ∩ aDa = 1`, `D = ⟨b, c⟩`. If
`m = |bc|` satisfies `m ≥ 12` and `m⁴ ≥ 20q³`, the Cayley graph has a Hamilton cycle. (The page asks for
`m ≥ 40`; `|ac| ≥ 3` follows from the other hypotheses.) -/
theorem hamilton_cycle_of_pgl [DecidableEq G] [Fintype F] (hq : Odd (Fintype.card F)) (f : G →* PGL(2, F))
    (hf : Function.Injective f) (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm : 12 ≤ orderOf (b * c)) (hmq : 20 * Fintype.card F ^ 3 ≤ orderOf (b * c) ^ 4) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have h2 : (2 : F) ≠ 0 := by
    refine Ring.two_ne_zero fun h => ?_
    have := FiniteField.even_card_iff_char_two.1 h
    obtain ⟨k, hk⟩ := hq; omega
  refine hamilton_cycle_of_distance h2 f hf a b c ha hb hc hab hac hbc hgen h3 hfree hm fun hbip => ?_
  have hbD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  obtain ⟨χ, M, S⟩ := sys_of_pgl h2 f hf ha hb hc hab hac hbc hgen h3 hbip hfree (by omega)
  have F' : Free2 a b c (Subgroup.closure {b, c}) (orderOf (b * c)) :=
    ⟨⟨⟨S.I.a2, S.I.b2, S.braid, hbD⟩, S.I.c2, rfl, hgen, S.aD⟩, hfree, card_dihedral S.I⟩
  have hb2 := S.ball_two
  have : Finite PGL(2, F) :=
    Finite.of_surjective _ (Matrix.ProjGenLinGroup.mk_surjective (n := Fin 2) (R := F))
  have hG : Nat.card G ≤ Fintype.card F ^ 3 := (Nat.card_le_card_of_injective f hf).trans card_pgl
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c}), card_dihedral S.I] at hG
  set m := orderOf (b * c)
  set v := Nat.card (G ⧸ Subgroup.closure {b, c})
  have h40 : 40 * v ≤ m ^ 3 := by
    refine Nat.le_of_mul_le_mul_right (c := m) ?_ (by omega)
    calc 40 * v * m = 20 * (v * (2 * m)) := by ring
      _ ≤ 20 * Fintype.card F ^ 3 := Nat.mul_le_mul_left _ hG
      _ ≤ m ^ 4 := hmq
      _ = m ^ 3 * m := by ring
  have key : ∀ p, 8 * (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤ m := by
    intro p
    have h5 := dist_mul_ball F'.toPts ((1 : G) : G ⧸ Subgroup.closure {b, c}) p 2
    set R := (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p
    have h6 : (R + 1) * m ^ 2 ≤ 5 * v := (Nat.mul_le_mul_left _ hb2).trans h5
    have h7 : 8 * (R + 1) * m ^ 2 ≤ m * m ^ 2 := by nlinarith
    have := Nat.le_of_mul_le_mul_right h7 (by positivity)
    omega
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun p _ => key p).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]
end

end Pgl2

#print axioms Pgl2.loop_points
#print axioms Pgl2.sq_le_ball
#print axioms Pgl2.hamilton_cycle_of_distance
#print axioms Pgl2.hamilton_cycle_of_pgl
